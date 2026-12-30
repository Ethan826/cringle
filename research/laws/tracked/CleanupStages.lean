import CleanupLines
import CaughtErrors
/-! The last two parts of C1a: each cleanup runs its first line at once, and one that is over
without an error or an exit has run its last line.

`Stage` follows an announced cleanup from its first line to its last. Between two steps the first
line is due, or it is the next thing that runs, or it has run. Then the cleanup itself runs, under
the frame `overs`. After that comes the last line, and then the value goes back to the block. Every
other state is `plain`, or an error or an exit is on its way. -/
namespace Cringle.Tracked

/-- The code of the mode has the lines of its cleanups. -/
def Mode.lined : Mode → Prop
  | .ready p | .run p => Lined p
  | .wait _ (some (_, release)) =>
    ∃ p : Val → Prog, (∀ v, release v = (Line.release v).around (p v)) ∧ ∀ v, Lined (p v)
  | _ => True

/-- Where an announced program stands. -/
inductive Stage (t : Trace) : Mode → Stack → Prop
  /-- No cleanup is right below the code that runs. -/
  | plain {m k} : Fine linesRight t → Guarded k → isCleaning k = false → m.lined → Stage t m k
  | leaves {o k} : Fine linesRight t → Guarded k → (∀ v, o ≠ .value v) → Stage t (.out o) k
  /-- A cleanup starts. -/
  | due {line p k} : Due t line → Guarded k → Lined p → Stage t (.run (line.around p)) k
  | first {line p k} : Due t line → Guarded k → Lined p →
      Stage t (.run (.code line.label)) (.next (fun _ => .bind p overs) :: k)
  /-- Its first line has run. -/
  | begun {v p k} : Fine linesRight t → Guarded k → Lined p →
      Stage t (.out (.value v)) (.next (fun _ => .bind p overs) :: k)
  | runs {p k} : Fine linesRight t → Guarded k → Lined p → Stage t (.run (.bind p overs)) k
  /-- It has come to its end. -/
  | ends {v k} : Fine linesRight t → Guarded k → Stage t (.run (overs v)) k
  | last {v k} : Fine linesRight t → Guarded k →
      Stage t (.run (.code Line.over.label)) (.next (fun _ => .ret v) :: k)
  /-- Its last line has run. -/
  | said {u v k} : Fine linesRight t → Guarded k → isOver t = true →
      Stage t (.out (.value u)) (.next (fun _ => .ret v) :: k)
  | returns {v k} : Fine linesRight t → Guarded k → isOver t = true → Stage t (.run (.ret v)) k
  | over {v k} : Fine linesRight t → Guarded k → isOver t = true → Stage t (.out (.value v)) k

/-- The steps that succeeded and the resources that the stack owes have numbers below the next one.
A step that still waits has a higher number than those. -/
def KnownNow (s : State) : Prop :=
  match s.mode with
  | .wait step _ => step < s.fresh ∧ Known s.trace step s.stack
  | _ => Known s.trace s.fresh s.stack

/-- The invariant of an announced run. -/
def Follows (s : State) : Prop := KnownNow s ∧ Stage s.trace s.mode s.stack

/-- Nothing is wrong so far, and no line is due. -/
structure Steady (s : State) : Prop where
  fine : Fine linesRight s.trace
  known : Known s.trace s.fresh s.stack
  guarded : Guarded s.stack

/-- The same, and no cleanup is right below. -/
structure Sure (s : State) : Prop extends Steady s where
  free : isCleaning s.stack = false

theorem Steady.emit {s : State} (h : Steady s) {e : Event}
    (passes : ∀ more, linesRight s.trace e more = true)
    (other : ∀ step v, e ≠ .ended step (.ok v)) : Steady (s.emit [e]) :=
  ⟨h.fine.snoc passes, h.known.snoc (Nat.le_refl _) fun step v same => absurd same (other step v),
    h.guarded⟩

/-- An event that these parts say nothing about. The rule may have used up some numbers. -/
theorem Sure.silent {s : State} (h : Sure s) (e : Event) (silent : isSilent e = true := by rfl)
    (other : ∀ step v, e ≠ .ended step (.ok v) := by simp) : Sure (s.emit [e]) :=
  ⟨h.toSteady.emit (linesRight_silent silent _) other, h.free⟩

theorem Sure.later {s : State} (h : Sure s) : Sure { s with fresh := s.fresh + 1 } :=
  ⟨⟨h.fine, h.known.more (Nat.le_succ _), h.guarded⟩, h.free⟩

namespace State

theorem follows_out {s : State} {o : Out} (h : Steady s) (mode : s.mode = .out o)
    (free : isCleaning s.stack = false ∨ ∀ v, o ≠ .value v) : Follows s := by
  unfold Follows KnownNow
  rw [mode]
  refine ⟨h.known, ?_⟩
  rcases free with free | other
  · exact .plain h.fine h.guarded free trivial
  · exact .leaves h.fine h.guarded other

theorem follows_sure {s : State} {o : Out} (h : Sure s) (mode : s.mode = .out o) : Follows s :=
  follows_out h.toSteady mode (.inl h.free)

/-- A rule goes on with this code. -/
theorem follows_run {s : State} {p : Prog} (h : Sure s) (mode : s.mode = .run p)
    (lined : Lined p) : Follows s := by
  unfold Follows KnownNow
  rw [mode]
  exact ⟨h.known, .plain h.fine h.guarded h.free lined⟩

theorem steady_notice {s : State} (h : Steady s) (no : Nat) : Steady (s.notice no) := by
  unfold notice
  split
  · exact h
  · exact Steady.emit (s := { s with noticed := s.noticed ++ [no] }) (e := .noticed no)
      ⟨h.fine, h.known, h.guarded⟩
      (linesRight_silent rfl _) (by simp)

theorem fits_notice {s : State} {job : Job} (h : job.fits s.trace s.fresh) (no : Nat) :
    job.fits (s.notice no).trace (s.notice no).fresh := by
  unfold notice
  split
  · exact h
  · exact h.snoc (e := .noticed no) (Nat.le_refl _) (by simp)

theorem steady_note {s : State} (h : Steady s) (es : List (Nat × Err)) : Steady (s.note es) := by
  suffices ∀ s : State, Steady s → Steady (es.foldl (fun s e => s.notice e.1) s) from
    have := this s h; ⟨this.fine, this.known, this.guarded⟩
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun _ h => ih _ (steady_notice h _)

theorem stack_note (s : State) (es : List (Nat × Err)) : (s.note es).stack = s.stack := by
  suffices ∀ s : State, (es.foldl (fun s e => s.notice e.1) s).stack = s.stack from this s
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun s => (ih _).trans (stack_notice s _)

theorem sure_note {s : State} (h : Sure s) (es : List (Nat × Err)) : Sure (s.note es) :=
  ⟨steady_note h.toSteady es, by rw [stack_note]; exact h.free⟩

theorem sure_throw {s : State} (h : Sure s) (e : Err) (by_ : By) : Sure (s.throw e by_) :=
  have := h.later.silent (.raised s.fresh e by_)
  ⟨⟨this.fine, this.known, this.guarded⟩, this.free⟩

theorem follows_report {s : State} (h : Sure s) (e : Err) (x : Exit) :
    Follows ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) :=
  have := sure_note (h.later.silent (.raised s.fresh e .library)) [(s.fresh, e)]
  follows_sure (o := .leave x) ⟨⟨this.fine, this.known, this.guarded⟩, this.free⟩ rfl

theorem follows_look {s : State} (h : Sure s) (o : Out) : Follows (s.look o) := by
  have seen := h.silent .seen
  unfold look
  split
  · exact follows_sure ⟨⟨seen.fine, seen.known, seen.guarded⟩, seen.free⟩ rfl
  · exact follows_sure ⟨⟨seen.fine, seen.known, seen.guarded⟩, seen.free⟩ rfl
  · exact follows_sure ⟨⟨h.fine, h.known, h.guarded⟩, h.free⟩ rfl

theorem follows_endBlock {s : State} (h : Sure s) (o : Out) : Follows (s.endBlock o) := by
  unfold endBlock
  split
  · exact follows_report h _ _
  · exact follows_report (sure_note h _) _ _
  · exact follows_look h _

theorem follows_finish {s : State} (h : Sure s) (o : Out) (errors : List (Nat × Err)) :
    Follows (s.finish o errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact follows_look (sure_note h _) _
    · exact follows_endBlock (sure_throw h _ _) _
  · exact follows_endBlock h _

/-- A scope goes on with its next release, whose line is due, or the block ends. -/
theorem follows_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)} (h : Sure s) (ended : Ended s.trace)
    (fits : ∀ job ∈ owed, job.fits s.trace s.fresh)
    (resources : owed.all (·.resource.isSome) = true) :
    Follows (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    refine follows_finish ⟨h.toSteady.emit (fun _ => ?_) (by simp), h.free⟩ _ _
    exact finishesRight_ended ended _
  | cons job rest =>
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at resources
    obtain ⟨⟨r, resource⟩, _⟩ := resources
    obtain ⟨⟨p, run, lined⟩, _⟩ := fits job (by simp)
    have known : Known (s.trace ++ [.release r id]) s.fresh s.stack :=
      h.known.snoc (Nat.le_refl _) (by simp)
    dsimp only
    rw [resource, run, resource]
    refine ⟨known.cons (f := .cleaning id kind rest out errors) fun job m =>
      (fits job (by simp [m])).snoc (Nat.le_refl _) (by simp), .due ?_ ?_ lined⟩
    · refine Owes.snoc h.fine (fun _ _ => trivial) fun more next => ?_
      exact Bool.and_eq_true_iff.mpr ⟨next, finishesRight_ended ended _⟩
    · exact h.guarded.push h.free _

/-- A block opens. -/
theorem follows_enter {s : State} (h : Sure s) (kind : Kind) {frame : Id → Frame} {body : Prog}
    (top : (frame s.fresh).lined s.trace s.fresh)
    (free : ∀ k, isCleaning (frame s.fresh :: k) = false)
    (lined : Lined body) : Follows (s.enter kind frame body) := by
  have entered := h.later.silent (.enter s.fresh kind)
  refine follows_run ⟨⟨entered.fine, ?_, h.guarded.push h.free _⟩, free _⟩ rfl lined
  have : Known s.trace s.fresh (frame s.fresh :: s.stack) := h.known.cons top
  exact this.snoc (Nat.le_succ _) (by simp)

theorem follows_recovered {s : State} (h : Sure s) (id : Id) (reason : Stop) (pick : Pick)
    {next : Stop → Prog} (lined : ∀ s, Lined (next s)) :
    Follows (s.recovered id reason pick next) := by
  have h := h.silent (.closed id)
  unfold recovered
  dsimp only
  split
  · exact follows_endBlock (sure_throw h _ _) _
  · exact follows_report h _ _
  · exact follows_look h _
  · exact follows_enter h _ (by trivial) (fun _ => rfl) (lined _)

/-! ## An outcome goes through one frame -/

/-- At the end of a layer that is no cleanup, `finishesRight` asks nothing. -/
theorem ends_body {s : State} {f : Frame} {o : Out} {id : Id} {kind : Kind} {below : List Layer}
    (h : Reaches s f o) (layers : layersOf (f :: s.stack) = .body id kind :: below)
    (e : Event) : finishesRight s.trace e = true := by
  refine finishesRight_reaches (.inr fun b kind' out failed rest same => ?_) e
  obtain ⟨_, same', _⟩ := top_body (h.at_.2.trans layers)
  rw [same'] at same
  cases same

theorem follows_guard {s : State} {id : Id} {kind : Kind} {owed : List Job} {o : Out} {k : Stack}
    (sound : isSound (.guard id kind owed :: k) = true) (h : Sure { s with stack := k })
    (top : ∀ job ∈ owed, job.fits s.trace s.fresh) :
    Follows ({ s with stack := k }.pass o (.guard id kind owed)) := by
  suffices ∀ s' : State, Sure s' → (∀ job ∈ owed, job.fits s'.trace s'.fresh) →
      Follows ((s'.emit [.clean id kind (why o)]).tidy id kind owed o []) by
    cases o with
    | thrown no e =>
      refine this _ ⟨steady_notice h.toSteady no, by rw [stack_notice]; exact h.free⟩
        fun job m => ?_
      exact fits_notice (s := { s with stack := k }) (top job m) no
    | _ => exact this _ h top
  intro s h top
  cases kind with
  | «scope» =>
    have resources : owed.all (·.resource.isSome) = true := by
      simp only [isSound, Bool.and_eq_true] at sound
      exact sound.1.1
    exact follows_tidy (h.silent (.clean id .scope _))
      (.inr (by simp [emit, isOver, nextIs]))
      (fun job m => (top job m).snoc (Nat.le_refl _) (by simp)) resources
  | «ensuring» =>
    match owed, sound with
    | [⟨none, cleanup⟩], _ =>
      obtain ⟨⟨p, run, lined⟩, _⟩ := top _ (List.mem_singleton.mpr rfl)
      obtain rfl : cleanup = Line.cleanup.around p := run
      have known := h.known.snoc (e := .clean id .ensuring (why o)) (Nat.le_refl _) (by simp)
      have due : Due (s.trace ++ [.clean id .ensuring (why o)]) .cleanup :=
        Owes.snoc h.fine (fun _ _ => trivial) fun more next =>
          Bool.and_eq_true_iff.mpr ⟨next, rfl⟩
      have goes : Follows ((s.emit [.clean id .ensuring (why o)]).push
          (.cleaning id .ensuring [] o []) (Line.cleanup.around p)) :=
        ⟨known.cons (f := .cleaning id .ensuring [] o []) (by simp [Frame.lined]),
          .due due (h.guarded.push h.free _) lined⟩
      simpa [tidy, emit, push, go] using goes
  | _ => simp [isSound] at sound

theorem follows_cleaning {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (inStep : InStep s) (h : Sure { s with stack := k })
    (top : ∀ job ∈ owed, job.fits s.trace s.fresh) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k)
    (over : ∀ v, o = .value v → isOver s.trace = true) :
    Follows ({ s with stack := k }.pass o (.cleaning id kind owed out errors)) := by
  have sound := inStep.isSound
  rw [stack] at sound
  have resources : owed.all (·.resource.isSome) = true := by
    simp only [isSound, Bool.and_eq_true] at sound
    simp [sound]
  cases o with
  | value v => cases out <;> exact follows_tidy h (.inr (over v rfl)) top resources
  | leave x =>
    have leaving : Leaving s x := by simpa [InStep, mode] using inStep
    have := leaving.down
    simp [stack, goesDown] at this
  | thrown no e =>
    have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
    obtain ⟨way, error, noticed, _⟩ := mid_notice (numbers := []) mid (.inl rfl)
    have moved : State.notice { s with stack := k } no = { s.notice no with stack := k } := by
      unfold notice; split <;> rfl
    have ended : Ended (State.notice { s with stack := k } no).trace := by
      rw [moved]
      refine .inl ?_
      show (read (s.notice no).trace).way ≠ _
      rw [noticed.at_.1]
      rcases error with rfl | rfl <;> simp
    have caught : Sure (State.notice { s with stack := k } no) :=
      ⟨steady_notice h.toSteady no, by rw [stack_notice]; exact h.free⟩
    have fits : ∀ job ∈ owed, job.fits (State.notice { s with stack := k } no).trace
        (State.notice { s with stack := k } no).fresh :=
      fun job m => fits_notice (s := { s with stack := k }) (top job m) no
    cases out with
    | value v => exact follows_tidy caught ended fits resources
    | _ =>
      exact follows_tidy (s := State.note { s with stack := k } [(no, e)])
        ⟨⟨caught.fine, caught.known, caught.guarded⟩, caught.free⟩ ended fits resources

/-- A plain `finally` is over. -/
theorem follows_endFinally {s : State} {id : Id} {out result : Out} {tail : Tail} (h : Sure s)
    (reaches : Reaches s (.inFinally id out tail) result)
    (over : ∀ v, result = .value v → isOver s.trace = true) :
    Follows (s.endFinally id out tail result) := by
  have finishes (e : Event) : finishesRight s.trace e = true := by
    cases result with
    | value v => exact finishesRight_ended (.inr (over v rfl)) e
    | _ => exact finishesRight_reaches (.inl (by rw [reaches.at_.1]; simp [Way.after])) e
  have left (how : Ending) : Sure (s.emit [.left id .plain how]) :=
    ⟨h.toSteady.emit (fun _ => finishes _) (by simp), h.free⟩
  have kept (how : Ending) (x : Exit) :
      Sure { s.emit [.left id .plain how] with stack := remember x s.stack } :=
    ⟨⟨(left how).fine, (left how).known.remember x, h.guarded.remember x⟩,
      (isCleaning_remember x _).trans h.free⟩
  have same {s s' : State} (h : Sure s) (trace : s'.trace = s.trace) (fresh : s'.fresh = s.fresh)
      (stack : s'.stack = s.stack) {o : Out} (mode : s'.mode = .out o) : Follows s' :=
    follows_sure ⟨⟨trace ▸ h.fine, by rw [trace, fresh, stack]; exact h.known,
      stack ▸ h.guarded⟩, stack ▸ h.free⟩ mode
  unfold endFinally
  cases out <;> cases result <;> cases tail <;>
    first | exact same (left _) rfl rfl rfl rfl | exact same (kept _ _) rfl rfl rfl rfl

theorem follows_pass {s : State} {o : Out} {f : Frame} {k : Stack} (inStep : InStep s)
    (fine : Fine linesRight s.trace) (known : Known s.trace s.fresh (f :: k))
    (guarded : Guarded (f :: k)) (mode : s.mode = .out o) (stack : s.stack = f :: k)
    (over : ∀ v, o = .value v → isCleaning (f :: k) = true → isOver s.trace = true) :
    Follows ({ s with stack := k }.pass o f) := by
  have kept : Steady { s with stack := k } := ⟨fine, known.tail, guarded.1⟩
  have top := known.top
  have sure (other : f ≠ .next overs := by simp) (unmarked : ∀ x, f ≠ .closer x := by simp) :
      Sure { s with stack := k } := ⟨kept, guarded.below other unmarked⟩
  have out {s' : State} (h : Sure s') (o : Out) : Follows { s' with mode := .out o } :=
    follows_sure ⟨⟨h.fine, h.known, h.guarded⟩, h.free⟩ rfl
  have left {id : Id} {kind : Kind} {below : List Layer} (plain : isPlainFrame f = true)
      (layers : layersOf (f :: k) = .body id kind :: below) (h : Sure { s with stack := k }) :
      Sure (State.emit { s with stack := k } [.left id kind .finished]) :=
    ⟨h.toSteady.emit (fun _ => ends_body (reaches_of_good inStep mode stack plain) layers _)
      (by simp), h.free⟩
  cases f with
  | next more =>
    cases o with
    | value v =>
      cases cleaning : isCleaning k with
      | true =>
        rcases guarded.2 cleaning with same | ⟨_, same⟩
        · cases same
          exact ⟨kept.known, .ends fine kept.guarded⟩
        · cases same
      | false => exact ⟨kept.known, .plain fine kept.guarded cleaning (top v)⟩
    | _ => exact follows_out ⟨fine, kept.known, kept.guarded⟩ rfl (.inr (by simp))
  | closer x =>
    cases o with
    | thrown no e =>
      have noted := steady_note kept [(no, e)]
      exact follows_out (o := .leave x) ⟨noted.fine, noted.known, noted.guarded⟩ rfl
        (.inr (by simp))
    | _ => exact follows_out (o := .leave x) ⟨fine, kept.known, kept.guarded⟩ rfl (.inr (by simp))
  | closedCallee x =>
    have free := guarded.below (by simp) (by simp)
    cases o <;> exact follows_sure ⟨⟨fine, kept.known, kept.guarded⟩, free⟩ rfl
  | guard id kind owed => exact follows_guard (stack ▸ inStep.isSound) sure top
  | cleaning id kind owed out errors =>
    exact follows_cleaning inStep sure top mode stack fun v value => over v value rfl
  | inFinally id out tail =>
    exact follows_endFinally sure (reaches_of_good inStep mode stack rfl)
      fun v value => over v value rfl
  | tryCatch other =>
    cases o with
    | thrown no e =>
      have caught := Sure.silent (sure (by simp) (by simp)) (.caught no)
      exact follows_run ⟨⟨caught.fine, caught.known, caught.guarded⟩, caught.free⟩ rfl (top e)
    | _ => exact out sure _
  | recover id selects next =>
    have ends := out (left rfl rfl sure) o
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Follows (if to = some id then _ else _ : State)
        split
        · exact follows_recovered sure _ _ _ top
        · exact ends
      | _ => exact ends
    | _ => exact ends
  | clause id =>
    have answered := Sure.silent (sure (by simp) (by simp)) (.answered id (why o))
    cases o with
    | leave => exact out answered _
    | _ => exact follows_look answered _
  | tryFinally id cleanup tail =>
    obtain ⟨p, rfl, lined⟩ := top
    have known := kept.known.snoc (e := .clean id .plain (why o)) (Nat.le_refl _) (by simp)
    refine ⟨known.cons (f := .inFinally id o tail) trivial, .due ?_ (kept.guarded.push
      (guarded.below (by simp) (by simp)) _) lined⟩
    exact Owes.snoc fine (fun _ _ => trivial) fun more next =>
      Bool.and_eq_true_iff.mpr ⟨next, rfl⟩
  | handle id => exact out (left rfl rfl sure) _
  | replacement id => exact out (left rfl rfl sure) _
  | callee id => exact out (left rfl rfl sure) _

end State
end Cringle.Tracked
