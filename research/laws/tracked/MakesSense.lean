import ClosesQuietly
import CaughtErrors
import NumbersUsed
/-! The proof of C1c: a trace makes sense. Each event says truly what came before it, no two
steps, blocks or errors have the same number, and no resource gets two owners.

NumbersUsed.lean proves the part about numbers. For the other part, `Sensible` says that every
event so far passed the check of the claim. Each rule of the machine keeps it, because at each
event the reader stands where the machine does (`InStep`). An event that says how a piece of code
ended comes just when that outcome is under way (`Reaches`). An error is noticed while it is on
its way, with one exception that has to be ruled out: a block that succeeded may note the errors
of its cleanup again at its end. The library has caught each of them by then (CaughtErrors.lean),
so that records nothing. -/
namespace Cringle.Tracked

/-- The check of `makesSense` at one event. -/
def saysTrue (before : Now) (e : Event) : Bool :=
  let isTrue : Why → Bool
    | .returned _ => before.way = .runs
    | .threw no => before.way.error = some no
    | .closing => (before.way matches .leaves _)
  match e with
  | .ended step _ => before.way = .waits step
  | .clean _ _ why | .answered _ why => isTrue why
  | .left _ .plain how => how = .cut ↔ before.way ≠ .runs
  | .caught no | .noticed no => isTrue (.threw no)
  | .closed b => before.way.recovery = some b
  | _ => true

/-- Every event so far says truly what came before it. -/
def Sensible (s : State) : Prop := makesSense s.trace = true

namespace State

/-! ## One event -/

theorem sensible_emit {s : State} {e : Event} (h : Sensible s)
    (true_ : saysTrue ((read s.trace).before e) e = true) : Sensible (s.emit [e]) := by
  show follow (fun before e _ _ => saysTrue before e) (s.trace ++ [e]) = true
  rw [follow_snoc (fun before e _ => saysTrue before e), Bool.and_eq_true]
  exact ⟨h, true_⟩

/-- An event that says nothing about what came before it. -/
theorem sensible_free {s : State} (h : Sensible s) (e : Event)
    (free : ∀ before, saysTrue before e = true := by exact fun _ => rfl) :
    Sensible (s.emit [e]) := sensible_emit h (free _)

/-- The way that an outcome takes is the one that its event tells. -/
theorem saysTrue_why {now : Now} {o : Out} (way : now.way = .after o) (id : Id) (kind : Kind) :
    saysTrue now (.clean id kind (why o)) = true ∧ saysTrue now (.answered id (why o)) = true := by
  cases o <;> simp [saysTrue, why, way, Way.after, Way.error]

/-! ## Errors and reports -/

/-- The library catches an error that is on its way. -/
theorem sensible_notice {s : State} {no : Nat} (h : Sensible s)
    (onItsWay : (read s.trace).way.error = some no) : Sensible (s.notice no) := by
  unfold notice
  split
  · exact h
  · refine sensible_emit (s := { s with noticed := _ }) h ?_
    exact decide_eq_true onItsWay

theorem sensible_note {s : State} {no : Nat} {e : Err} (h : Sensible s)
    (onItsWay : (read s.trace).way.error = some no) : Sensible (s.note [(no, e)]) :=
  sensible_notice h onItsWay

/-- Errors that the library has caught already are not recorded again. -/
theorem sensible_note_caught {s : State} {errors : List (Nat × Err)} (h : Sensible s)
    (caught : Caught s.noticed errors) : Sensible (s.note errors) := by
  unfold Sensible
  rw [(note_caught caught).1]
  exact h

theorem sensible_throw {s : State} (h : Sensible s) (e : Err) (by_ : By) :
    Sensible (s.throw e by_) := sensible_free (s := { s with fresh := _, mode := _ }) h _

/-- The library reports in closed code, and it catches its own report at once. -/
theorem sensible_report {s : State} {x : Exit} {e : Err} (h : Sensible s)
    (closed : closedBy (read s.trace).layers = some x) (refusal : isRefusal e .library = true) :
    Sensible ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) := by
  refine sensible_note
    (sensible_free (s := { s with fresh := s.fresh + 1 }) h (.raised s.fresh e .library)) ?_
  rw [read_emit]
  have closed : ∃ y, closedBy (read s.trace).run.layers = some y := by
    unfold Now.run
    split
    · exact ⟨_, rfl⟩
    · exact ⟨x, closed⟩
  obtain ⟨y, closed⟩ := closed
  show ((read s.trace).run.throw s.fresh e .library).way.error = _
  cases e <;> simp [isRefusal] at refusal <;>
    simp [Now.throw, closed, isRefusal, Way.error]

theorem sensible_refuse {s : State} {x : Exit} {want : Frame → Bool} (h : Sensible s)
    (mid : Mid s .runs []) (blocks : ∀ f, want f = true → f.isBlock = true)
    (refused : seek want false none s.stack = .refused x) : Sensible (s.refuse x) :=
  sensible_report h (mid.closedBy.trans (closedBy_of_refused blocks mid.sound refused).1) rfl

theorem sensible_endEarly {s : State} {way : Way} {numbers : List Nat} {x : Exit}
    (h : Sensible s) (mid : Mid s way numbers)
    (refused : seek (fun _ => false) false none s.stack = .refused x) :
    Sensible (s.endEarly x) :=
  sensible_report h
    (mid.closedBy.trans (closedBy_of_refused nothing_isBlock mid.sound refused).1) rfl

theorem sensible_look {s : State} (h : Sensible s) (o : Out) : Sensible (s.look o) := by
  unfold look
  split
  · exact sensible_free h _
  · exact sensible_free h _
  · exact h

/-! ## The end of a block -/

theorem sensible_endBlock {s : State} {out : Out} (h : Sensible s) (passes : Passes s out) :
    Sensible (s.endBlock out) := by
  unfold endBlock
  split
  · exact sensible_endEarly h passes.1 (by assumption)
  · rename_i no e refused
    have here : Mid s (.throws no e) [no] := passes
    obtain ⟨way, _, mid, _⟩ := mid_notice (numbers := []) here (.inl rfl)
    exact sensible_endEarly (s := s.note [(no, e)])
      (sensible_note h (by rw [here.at_.1]; rfl)) (Mid.of mid)
      ((congrArg _ (stack_notice s no)).trans refused)
  · exact sensible_look h _

/-- At the end of a block that succeeded, a cancellation makes the machine note the errors of the
cleanup while no error is on its way. That is no news, since the library has caught them. -/
theorem sensible_finish {s : State} {out : Out} {errors : List (Nat × Err)} (h : Sensible s)
    (tidied : Tidied s out errors) (caught : ∀ v, out = .value v → Caught s.noticed errors) :
    Sensible (s.finish out errors) := by
  unfold finish
  split
  · rename_i v first more
    obtain ⟨_, mid⟩ := tidied
    dsimp only
    split
    · exact sensible_look (sensible_note_caught h (caught v rfl)) _
    · exact sensible_endBlock (sensible_throw h _ _)
        (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inr ⟨rfl, v, rfl⟩))
  · rename_i other
    refine sensible_endBlock h ?_
    unfold Tidied at tidied
    split at tidied
    · exact absurd rfl (other _ _ _ rfl)
    · exact tidied

theorem sensible_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)} (h : Sensible s)
    (cleaned : Cleaned s (.cleaning id kind owed out errors))
    (caught : ∀ v, out = .value v → Caught s.noticed errors) :
    Sensible (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    have librarys : kind.isLibrarys = true := by
      have := cleaned.sound
      simp only [isSound, Bool.and_eq_true] at this
      simp [this]
    refine sensible_finish (sensible_free h _ ?_) (tidied cleaned) caught
    cases kind <;> simp [Kind.isLibrarys] at librarys <;> exact fun _ => rfl
  | cons job rest =>
    show Sensible (s.emit (job.resource.toList.map (.release · id)))
    cases job.resource with
    | none => simpa [emit, Sensible] using h
    | some r => exact sensible_free h _

/-- The program of a recovery has closed, and the exit was on its way to that recovery. -/
theorem sensible_recovered {s : State} {id : Id} {selects : Stop → Pick} {next : Stop → Prog}
    {reason : Stop} (pick : Pick) (h : Sensible s)
    (reaches : Reaches s (.recover id selects next) (.leave (.stop reason (some id)))) :
    Sensible (s.recovered id reason pick next) := by
  have mid := mid_closed reaches
  have closed : Sensible (s.emit [.closed id]) := by
    refine sensible_emit h ?_
    simp [saysTrue, Now.before, reaches.at_.1, Way.after, Way.recovery]
  unfold recovered
  dsimp only
  split
  · exact sensible_endBlock (sensible_throw closed _ _)
      (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩))
  · exact sensible_endEarly closed mid (by assumption)
  · exact sensible_look closed _
  · exact sensible_free (s := { s.emit [.closed id] with fresh := _ }) closed _

/-! ## An outcome goes through one frame -/

theorem sensible_guard {s : State} {id : Id} {kind : Kind} {owed : List Job} {o : Out} {k : Stack}
    (inStep : InStep s) (h : Sensible s) (mode : s.mode = .out o)
    (stack : s.stack = .guard id kind owed :: k) :
    Sensible ({ s with stack := k }.pass o (.guard id kind owed)) := by
  have opens := opens_guard inStep mode stack
  have stack_ := stack_catchOut { s with stack := k } o
  have reaches := reaches_of_good inStep mode stack rfl
  have caught : Sensible (catchOut { s with stack := k } o) := by
    cases o with
    | thrown no e =>
      have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
      exact sensible_notice (s := { s with stack := k }) h (by simp [mid.at_.1, Way.error])
    | _ => exact h
  have cleans : Sensible ((catchOut { s with stack := k } o).emit [.clean id kind (why o)]) := by
    refine sensible_emit caught ?_
    have way := opens.way
    cases o with
    | value v => exact (saysTrue_why reaches.at_.1 id kind).1
    | _ =>
      show saysTrue (read (catchOut { s with stack := k } _).trace).reachEnd _ = true
      revert way
      generalize (read (catchOut { s with stack := k } _).trace).reachEnd = now
      intro way
      cases way' : now.way <;> simp_all [Way.out, saysTrue, why, Way.error]
  suffices Sensible (((catchOut { s with stack := k } o).emit [.clean id kind (why o)]).tidy
    id kind owed o []) by cases o <;> exact this
  have sound := reaches.sound
  cases kind with
  | «scope» =>
    refine sensible_tidy cleans (cleaned_scope opens ?_) (by simp [Caught])
    rw [stack_]
    have down : ∀ x, o = .leave x → goesDown x k = true := fun x same => by
      simpa [goesDown] using reaches.down x same
    cases o <;> simp_all [isSound, Kind.isLibrarys]
  | «ensuring» =>
    match owed, sound with
    | [⟨none, cleanup⟩], _ =>
      unfold Sensible at cleans ⊢
      simpa [tidy, push, go, emit] using cleans
  | _ => simp [isSound] at sound

theorem sensible_cleaning {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (inStep : InStep s) (keeps : KeepsCaught s)
    (h : Sensible s) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k) :
    Sensible ({ s with stack := k }.pass o (.cleaning id kind owed out errors)) := by
  obtain ⟨s', errors', cleaned, same, _, caught, over⟩ := cleaned_piece_exactly inStep mode stack
  rw [same]
  refine sensible_tidy ?_ cleaned (caught fun v value e m => keeps e ?_)
  · cases o with
    | thrown no e =>
      have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
      have onItsWay : (read s.trace).way.error = some no := by simp [mid.at_.1, Way.error]
      cases out <;> obtain ⟨rfl, _⟩ := over <;>
        exact sensible_notice (s := { s with stack := k }) h onItsWay
    | _ => cases out <;> obtain ⟨rfl, _⟩ := over <;> exact h
  · subst value
    simp [keptIn, stack, Frame.kept, m]

/-- A plain `finally` is over. It ended early exactly if an error or an exit left it. -/
theorem sensible_endFinally {s : State} {id : Id} {out result : Out} {tail : Tail}
    (h : Sensible s) (reaches : Reaches s (.inFinally id out tail) result) :
    Sensible (s.endFinally id out tail result) := by
  have ends (how : Ending) (true_ : how = .cut ↔ Way.after result ≠ .runs) :
      Sensible (s.emit [.left id .plain how]) := by
    refine sensible_emit h ?_
    exact decide_eq_true
      (show _ ↔ (read s.trace).reachEnd.way ≠ _ by rw [reaches.at_.1]; exact true_)
  unfold endFinally
  cases result <;> cases tail <;> exact ends _ (by simp [Way.after])

theorem sensible_pass {s : State} {o : Out} {f : Frame} {k : Stack} (inStep : InStep s)
    (keeps : KeepsCaught s) (h : Sensible s) (mode : s.mode = .out o) (stack : s.stack = f :: k) :
    Sensible ({ s with stack := k }.pass o f) := by
  have h' : Sensible { s with stack := k } := h
  have thrown {no : Nat} {e : Err} (same : o = .thrown no e) :
      (read s.trace).way.error = some no := by
    have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode, same] using inStep
    simp [mid.at_.1, Way.error]
  cases f with
  | guard id kind owed => exact sensible_guard inStep h mode stack
  | cleaning id kind owed out errors => exact sensible_cleaning inStep keeps h mode stack
  | tryCatch next =>
    cases o with
    | thrown no e =>
      refine sensible_emit (e := .caught no) h' ?_
      exact decide_eq_true (thrown rfl)
    | _ => exact h'
  | closer x =>
    cases o with
    | thrown no e => exact sensible_note h' (thrown rfl)
    | _ => exact h'
  | recover id selects next =>
    have left : Sensible (State.emit { s with stack := k } [.left id .recovery .finished]) :=
      sensible_free h' _
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Sensible (if to = some id then _ else _)
        split
        · rename_i same
          subst same
          exact sensible_recovered _ h' (reaches_of_good inStep mode stack rfl)
        · exact left
      | _ => exact left
    | _ => exact left
  | clause id =>
    have reaches := reaches_of_good inStep mode stack rfl
    have answered : Sensible (State.emit { s with stack := k } [.answered id (why o)]) :=
      sensible_emit h' (saysTrue_why reaches.at_.1 id .plain).2
    cases o with
    | leave x => exact answered
    | _ => exact sensible_look answered _
  | tryFinally id cleanup tail =>
    have reaches := reaches_of_good inStep mode stack rfl
    exact sensible_emit (e := .clean id .plain (why o)) h' (saysTrue_why reaches.at_.1 id .plain).1
  | inFinally id out tail =>
    exact sensible_endFinally h' (reaches_of_good inStep mode stack rfl)
  | handle id => exact sensible_free h' (.left id .handler .finished)
  | replacement id => exact sensible_free h' (.left id .replacement .finished)
  | callee id => exact sensible_free h' (.left id .generator .finished)
  | _ => cases o <;> exact h'

/-! ## Code runs, and the host answers -/

theorem sensible_start {s : State} (h : Sensible s) (mid : Mid s .runs []) (breaks : Option Err)
    (opens : Option (Id × (Val → Prog))) {by_ : By} :
    Sensible (s.start breaks opens by_) := by
  unfold start
  split
  · exact sensible_refuse h mid nothing_isBlock (by assumption)
  · exact sensible_look h _
  · exact sensible_throw h _ _
  · exact sensible_free (s := { s with fresh := _ }) h _

theorem sensible_unanswered {s : State} (h : Sensible s) (mid : Mid s .runs []) :
    Sensible s.unanswered := by
  unfold unanswered
  split
  · exact sensible_start h mid _ none
  · exact sensible_throw h _ _

theorem sensible_reserve {s : State} (h : Sensible s) (mid : Mid s .runs []) {next : Id → State}
    (goes : ∀ id, Sensible (next id)) : Sensible (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · refine sensible_refuse h mid ?_ (by assumption)
    intro f; cases f <;> simp [Frame.isBlock]
  · exact goes _
  · exact sensible_unanswered h mid

theorem sensible_begin {s : State} (h : Sensible s) (mid : Mid s .runs []) (breaks : Option Err)
    (p : Prog) : Sensible (s.begin breaks p) := by
  cases p with
  | host => exact sensible_start h mid breaks none
  | acquire release => exact sensible_reserve h mid fun _ => sensible_start h mid breaks _
  | finalizer cleanup => exact sensible_reserve h mid fun id => sensible_free h (.owned s.fresh id)
  | stop reason =>
    show Sensible (s.stop reason)
    unfold stop
    dsimp only
    split
    · refine sensible_refuse h mid ?_ (by assumption)
      intro f; cases f <;> simp [Frame.isBlock]
    · exact sensible_free h _
    · exact sensible_free h _
    · exact sensible_throw h _ _
  | ask key v =>
    show Sensible (s.ask key v)
    unfold ask
    dsimp only
    split
    · refine sensible_refuse h mid ?_ (by assumption)
      intro f; cases f <;> simp [Frame.isBlock]
    · exact sensible_free h (.asked _)
    · exact sensible_unanswered h mid
  | raise e => exact sensible_throw h _ _
  | code label => exact sensible_free h (.code label)
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    exact sensible_free (s := { s with fresh := s.fresh + 1 }) h (.enter _ _)
  | _ => exact h

/-- A step ends while the runner waits for it. -/
theorem sensible_answer {s : State} {step : Id} (h : Sensible s) (mid : Mid s (.waits step) [])
    (opens : Option (Id × (Val → Prog))) (reply : Reply) :
    Sensible (s.answer step opens reply) := by
  have ended : Sensible (s.emit [.ended step reply]) :=
    sensible_emit h (by simp [saysTrue, Now.before, mid.at_.1])
  cases reply with
  | pending => exact h
  | ok v =>
    cases opens with
    | none => exact sensible_look ended _
    | some pair =>
      exact sensible_look (s := { State.emit (s.emit [.ended step (.ok v)]) [.owned step pair.1]
        with stack := own pair.1 ⟨step, pair.2 v⟩ s.stack }) (sensible_free ended _) _
  | fail e =>
    unfold answer
    dsimp only
    split
    · split
      · exact sensible_look ended _
      · exact sensible_look (sensible_throw ended _ _) _
    · exact sensible_throw ended _ _

theorem sensible_hear {s : State} (h : Sensible s) (cancel : Option Err) :
    Sensible (s.hear cancel) := by
  unfold hear
  split
  · exact sensible_free (s := { s with aborted := _ }) h _
  · exact h

end State

/-! ## Every run -/

theorem sensible_step {s : State} (h : Sensible s) (inStep : InStep s) (keeps : KeepsCaught s)
    (i : Input) : Sensible (step i s) := by
  have heard := State.sensible_hear h i.cancel
  have good := fun ready => State.inStep_hear inStep ready i.cancel
  obtain ⟨mode, _, _⟩ := State.hear_same s i.cancel
  unfold step
  split
  · exact h
  · split
    · exact State.sensible_look heard _
    · exact State.sensible_free h .start
  · rename_i p run
    have good := good (by simp [run])
    rw [run] at mode
    simp only [InStep, mode] at good
    exact State.sensible_begin heard good.1 _ _
  · rename_i id opens wait
    have good := good (by simp [wait])
    rw [wait] at mode
    simp only [InStep, mode] at good
    exact State.sensible_answer heard good.1 _ _
  · rename_i o out
    have good := good (by simp [out])
    rw [out] at mode
    dsimp only
    split
    · exact State.sensible_free heard (.settled _ _)
    · exact State.sensible_pass good (keepsCaught_hear keeps _) heard mode (by assumption)

theorem sensible_run (p : Prog) (world : List Input) : Sensible (run p world) := by
  have from_ : ∀ s, Sensible s → InStep s → KeepsCaught s →
      Sensible (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h _ _ => h
    | cons i rest ih =>
      exact fun _ h inStep keeps =>
        ih _ (sensible_step h inStep keeps i) (inStep_step inStep i) (keepsCaught_step keeps i)
  exact from_ _ rfl (inStep_run p []) (keepsCaught_run p [])

/-- C1c. In every run, each event says truly what came before it, and no step, block or error
takes a number that an earlier one had. No resource gets a second owner. -/
theorem makesSense_always : C1c :=
  ⟨fun p world => sensible_run p world, numbersOnce_always⟩

end Cringle.Tracked
