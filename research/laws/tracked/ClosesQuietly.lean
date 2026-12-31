import BlockNumbers
/-! The proof of C1b: while a program closes, no code outside its cleanup comes back to life,
unless a plain `finally` makes JavaScript replace the close.

`Quietly` says that every event so far passed the check of C1b. Each rule of the machine keeps
it, because at each event the reader stands where the machine does (`InStep`), and the machine
asks its stack what the claim asks the layers of the reader (OpenCode.lean). Two facts are kept
beside it: the open blocks have different numbers, and an open that waits still reaches its
scope. -/
namespace Cringle.Tracked

/-- Every event so far came where C1b allows it. -/
def Quietly (s : State) : Prop :=
  follow (fun before e _ _ => runsOnlyOpenCode .byPlainFinally before e) s.trace = true

/-- C1b allows this event now. -/
def Allowed (s : State) (e : Event) : Prop :=
  runsOnlyOpenCode .byPlainFinally ((read s.trace).before e) e = true

/-- While an open waits, nothing closed lies between it and its scope. -/
def ReachesScope (s : State) : Prop := ∀ step scope release,
  s.mode = .wait step (some (scope, release)) →
    canReach (.body scope .scope) (layersOf s.stack) = true

/-- The invariant between two steps, beside `InStep`. -/
structure Closes (s : State) : Prop where
  quietly : Quietly s
  numbers : Distinct (namesIn s.stack) s.fresh
  scope : ReachesScope s

namespace State

/-! ## One event -/

theorem quietly_emit {s : State} {e : Event} (h : Quietly s) (allowed : Allowed s e) :
    Quietly (s.emit [e]) := by
  unfold Quietly at h ⊢
  show follow _ (s.trace ++ [e]) = true
  rw [follow_snoc (fun before e _ => runsOnlyOpenCode .byPlainFinally before e), h]
  exact allowed

/-- These events are always allowed: they start no code, and they end none. -/
def isFreeEvent : Event → Bool
  | .cancel _ | .ended .. | .release .. | .noticed _ => true
  | _ => false

theorem quietly_free {s : State} (h : Quietly s) (e : Event) (free : isFreeEvent e = true) :
    Quietly (s.emit [e]) := by
  refine quietly_emit h ?_
  cases e <;> first | rfl | simp [isFreeEvent] at free

theorem quietly_notice {s : State} (h : Quietly s) (no : Nat) : Quietly (s.notice no) := by
  unfold notice
  split
  · exact h
  · exact quietly_free (s := { s with noticed := s.noticed ++ [no] }) h _ rfl

theorem quietly_note {s : State} (h : Quietly s) (es : List (Nat × Err)) :
    Quietly (s.note es) := by
  suffices ∀ s : State, Quietly s → Quietly (es.foldl (fun s e => s.notice e.1) s) from this s h
  clear h
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun _ h => ih _ (quietly_notice h _)

theorem quietly_hear {s : State} (h : Quietly s) (cancel : Option Err) :
    Quietly (s.hear cancel) := by
  unfold hear
  split
  · exact quietly_free (s := { s with aborted := _ }) h _ rfl
  · exact h

/-! ## Errors and reports -/

/-- Code that runs may throw, and so may a step that failed or a cleanup that failed. -/
theorem quietly_throw {s : State} {e : Err} {by_ : By} (h : Quietly s)
    (way : (read s.trace).way = .runs ∨ (read s.trace).way = .fails e by_)
    (inRun : by_.endsRun = false) (plain : isRefusal e by_ = false) : Quietly (s.throw e by_) := by
  refine quietly_emit h ?_
  unfold Allowed runsOnlyOpenCode
  cases by_ with
  | runner | unanswered => exact Bool.noConfusion inRun
  | library =>
    cases e <;> simp [isRefusal] at plain <;> rcases way with way | way <;>
      simp [Now.before, way]
  | _ => rcases way with way | way <;> simp [Now.before, way]

/-- In closed code, the library may report that this code does not go on. -/
theorem quietly_report {s : State} {x : Exit} {e : Err} (h : Quietly s)
    (closed : closedBy (read s.trace).layers = some x)
    (report : e = .endedEarly ∨ e = .refused ∧ (read s.trace).way = .runs) :
    Quietly ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) := by
  refine quietly_note (quietly_emit (s := { s with fresh := s.fresh + 1 }) h ?_) _
  unfold Allowed runsOnlyOpenCode
  rcases report with rfl | ⟨rfl, way⟩ <;> simp [Now.before, *]

theorem quietly_refuse {s : State} {x : Exit} {want : Frame → Bool} (h : Quietly s)
    (mid : Mid s .runs []) (blocks : ∀ f, want f = true → f.isBlock = true)
    (refused : seek want false none s.stack = .refused x) : Quietly (s.refuse x) :=
  quietly_report h (mid.closedBy.trans (closedBy_of_refused blocks mid.sound refused).1)
    (.inr ⟨rfl, mid.at_.1⟩)

theorem quietly_endEarly {s : State} {way : Way} {numbers : List Nat} {x : Exit} (h : Quietly s)
    (mid : Mid s way numbers) (refused : seek (fun _ => false) false none s.stack = .refused x) :
    Quietly (s.endEarly x) :=
  quietly_report h (mid.closedBy.trans (closedBy_of_refused nothing_isBlock mid.sound refused).1)
    (.inl rfl)

/-! ## Checkpoints -/

theorem quietly_look {s : State} {o : Out} (h : Quietly s)
    (way : ∀ x, (read s.trace).way = .leaves x → ∃ y, o = .leave y) : Quietly (s.look o) := by
  rcases look_trace s o with same | ⟨same, _, _, stays⟩
  · unfold Quietly at h ⊢
    exact same ▸ h
  · have seen : Quietly (s.emit [.seen]) := by
      refine quietly_emit h ?_
      cases way' : (read s.trace).way with
      | leaves x => obtain ⟨y, leaves⟩ := way x way'; exact absurd leaves (stays y)
      | _ => simp [Allowed, runsOnlyOpenCode, Now.before, way']
    unfold Quietly at seen ⊢
    exact same ▸ seen

theorem quietly_look_passes {s : State} {o : Out} (h : Quietly s) (passes : Passes s o) :
    Quietly (s.look o) := by
  refine quietly_look h fun x way => ?_
  cases o with
  | value v => simp [passes.1.at_.1] at way
  | thrown no e => simp [Mid.at_ passes |>.1] at way
  | leave y => exact ⟨y, rfl⟩

/-! ## The end of a block -/

theorem quietly_endBlock {s : State} {out : Out} (h : Quietly s) (passes : Passes s out) :
    Quietly (s.endBlock out) := by
  unfold endBlock
  split
  · exact quietly_endEarly h passes.1 (by assumption)
  · rename_i no e refused
    obtain ⟨way, _, mid, _⟩ := mid_notice (numbers := []) passes (.inl rfl)
    exact quietly_endEarly (s := s.note [(no, e)]) (quietly_note h _) (Mid.of mid)
      ((congrArg _ (stack_notice s no)).trans refused)
  · exact quietly_look_passes h passes

theorem quietly_finish {s : State} {out : Out} {errors : List (Nat × Err)} (h : Quietly s)
    (tidied : Tidied s out errors) : Quietly (s.finish out errors) := by
  unfold finish
  split
  · rename_i v first more
    obtain ⟨_, mid⟩ := tidied
    dsimp only
    split
    · exact quietly_look (quietly_note h _) fun x way => by
        simp [(mid_notices _ mid).at_.1] at way
    · exact quietly_endBlock (quietly_throw h (.inr mid.at_.1) (by simp) (by simp [isRefusal]))
        (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inr ⟨rfl, v, rfl⟩))
  · rename_i other
    refine quietly_endBlock h ?_
    unfold Tidied at tidied
    split at tidied
    · exact absurd rfl (other _ _ _ rfl)
    · exact tidied

/-- C1b allows the end of a block if no closed code is on top, and if the block is not the recovery
that the stop on its way chose. -/
theorem quietly_left {s : State} {id : Id} {kind : Kind} {how : Ending} (h : Quietly s)
    (open_ : isStuck (read s.trace).reachEnd.layers = false)
    (other : (read s.trace).reachEnd.way.recovery ≠ some id) :
    Quietly (s.emit [.left id kind how]) := by
  refine quietly_emit h ?_
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true other, congrArg Bool.not open_⟩

/-- The same for the other events that end a layer. -/
def endsLayer : Event → Bool
  | .clean .. | .answered .. | .closed _ | .settled .. => true
  | _ => false

theorem quietly_ends {s : State} {e : Event} (h : Quietly s) (ends : endsLayer e = true)
    (open_ : isStuck (read s.trace).reachEnd.layers = false) : Quietly (s.emit [e]) := by
  refine quietly_emit h ?_
  cases e <;> simp [endsLayer] at ends <;> exact congrArg Bool.not open_

theorem quietly_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)} (h : Quietly s)
    (cleaned : Cleaned s (.cleaning id kind owed out errors)) :
    Quietly (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    refine quietly_finish (quietly_left h (not_isStuck cleaned.at_.2 rfl) ?_) (tidied cleaned)
    simp [cleaned.at_.1, Way.recovery]
  | cons job rest =>
    show Quietly (s.emit (job.resource.toList.map (.release · id)))
    cases job.resource with
    | none => simpa [emit, Quietly] using h
    | some r => exact quietly_free h _ rfl

/-! ## An outcome goes through one frame -/

/-- The recovery that an outcome goes to. -/
theorem recovery_after (o : Out) (b : Id) (h : (Way.after o).recovery = some b) :
    ∃ x, o = .leave x ∧ x.target = some b := by
  cases o with
  | leave x => cases x <;> first | exact ⟨_, rfl, h⟩ | simp [Way.after, Way.recovery] at h
  | _ => simp [Way.after, Way.recovery] at h

/-- A frame that ends with `left` is not the recovery that the exit goes to, since blocks have
different numbers. -/
theorem quietly_reaches {s : State} {f : Frame} {o : Out} {id : Id} {kind : Kind} {how : Ending}
    {top : Layer} {below : List Layer} (h : Quietly s) (reaches : Reaches s f o)
    (layers : layersOf (f :: s.stack) = top :: below) (open_ : isClosed top = false)
    (other : ∀ x, o = .leave x → x.target ≠ some id) :
    Quietly (s.emit [.left id kind how]) := by
  refine quietly_left h (not_isStuck (reaches.at_.2.trans layers) open_) fun same => ?_
  rw [reaches.at_.1] at same
  obtain ⟨x, leaves, target⟩ := recovery_after o id same
  exact other x leaves target

theorem other_of_distinct {f : Frame} {k : Stack} {o : Out} {id : Id} {fresh : Nat}
    (name : f.name = some id) (distinct : Distinct (namesIn (f :: k)) fresh)
    (sound : isSound k = true) (down : CanGo o k) : ∀ x, o = .leave x → x.target ≠ some id := by
  intro x leaves target
  have mem := mem_of_goesDown target sound (down x leaves)
  have once := distinct.once
  rw [namesIn_cons, name] at once
  exact (List.nodup_cons.mp once).1 mem

theorem quietly_recovered {s : State} {id : Id} {selects : Stop → Pick} {next : Stop → Prog}
    {reason : Stop} {x : Exit} (pick : Pick) (h : Quietly s)
    (reaches : Reaches s (.recover id selects next) (.leave x)) :
    Quietly (s.recovered id reason pick next) := by
  have mid := mid_closed reaches
  have closed : Quietly (s.emit [.closed id]) :=
    quietly_ends h rfl (not_isStuck reaches.at_.2 rfl)
  unfold recovered
  dsimp only
  split
  · exact quietly_endBlock (quietly_throw closed (.inl mid.at_.1) (by simp) (by simp [isRefusal]))
      (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩))
  · exact quietly_endEarly closed mid (by assumption)
  · exact quietly_look closed fun x way => by simp [mid.at_.1] at way
  · refine quietly_emit (s := { s.emit [.closed id] with fresh := _ }) closed ?_
    have way : (read (s.emit [.closed id]).trace).way = .runs := mid.at_.1
    simp [Allowed, runsOnlyOpenCode, Now.before, way]

theorem quietly_guard {s : State} {id : Id} {kind : Kind} {owed : List Job} {o : Out} {k : Stack}
    (inStep : InStep s) (h : Quietly s) (mode : s.mode = .out o)
    (stack : s.stack = .guard id kind owed :: k) :
    Quietly ({ s with stack := k }.pass o (.guard id kind owed)) := by
  have opens := opens_guard inStep mode stack
  have stack_ := stack_catchOut { s with stack := k } o
  have reaches := reaches_of_good inStep mode stack rfl
  have caught : Quietly (catchOut { s with stack := k } o) := by
    cases o <;> first | exact h | exact quietly_notice (s := { s with stack := k }) h _
  have cleans := quietly_ends (e := .clean id kind (why o)) caught rfl
    (not_isStuck opens.layers rfl)
  suffices Quietly (((catchOut { s with stack := k } o).emit [.clean id kind (why o)]).tidy
    id kind owed o []) by cases o <;> exact this
  have sound := reaches.sound
  cases kind with
  | «scope» =>
    refine quietly_tidy cleans (cleaned_scope opens ?_)
    rw [stack_]
    have down : ∀ x, o = .leave x → goesDown x k = true := fun x same => by
      simpa [goesDown] using reaches.down x same
    cases o <;> simp_all [isSound, Kind.isLibrarys]
  | «ensuring» =>
    match owed, sound with
    | [⟨none, cleanup⟩], _ =>
      unfold Quietly at cleans ⊢
      simpa [tidy, push, go, emit] using cleans
  | _ => simp [isSound] at sound

theorem quietly_cleaning {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (inStep : InStep s) (h : Quietly s)
    (mode : s.mode = .out o) (stack : s.stack = .cleaning id kind owed out errors :: k) :
    Quietly ({ s with stack := k }.pass o (.cleaning id kind owed out errors)) := by
  obtain ⟨s', errors', cleaned, same, caught, trace, all⟩ := cleaned_piece inStep mode stack
  rw [same]
  refine quietly_tidy ?_ cleaned
  suffices ∀ (caught : Trace) (s : State), Quietly s → (∀ e ∈ caught, ∃ no, e = .noticed no) →
      Quietly (s.emit caught) by
    have := this caught s h all
    unfold Quietly at this ⊢
    exact trace ▸ this
  intro caught
  induction caught with
  | nil => intro s h _; simpa [emit, Quietly] using h
  | cons e es ih =>
    intro s h all
    obtain ⟨no, rfl⟩ := all e (by simp)
    have := ih _ (quietly_free h (.noticed no) rfl) fun e m => all e (by simp [m])
    simpa [emit, Quietly] using this

theorem quietly_pass {s : State} {o : Out} {f : Frame} {k : Stack} (inStep : InStep s)
    (h : Quietly s) (distinct : Distinct (namesIn s.stack) s.fresh) (mode : s.mode = .out o)
    (stack : s.stack = f :: k) : Quietly ({ s with stack := k }.pass o f) := by
  have h' : Quietly { s with stack := k } := h
  rw [stack] at distinct
  have left {id : Id} {kind : Kind} {how : Ending} {top : Layer} {below : List Layer}
      (plain : isPlainFrame f = true)
      (layers : layersOf (f :: k) = top :: below) (open_ : isClosed top = false)
      (other : ∀ x, o = .leave x → x.target ≠ some id) :
      Quietly (State.emit { s with stack := k } [.left id kind how]) :=
    quietly_reaches h' (reaches_of_good inStep mode stack plain) layers open_ other
  have others {id : Id} (plain : isPlainFrame f = true) (name : f.name = some id)
      (down : ∀ x, goesDown x (f :: k) = true → isSound (f :: k) = true → goesDown x k = true) :
      ∀ x, o = .leave x → x.target ≠ some id := by
    have reaches := reaches_of_good inStep mode stack plain
    exact other_of_distinct name distinct (isSound_tail reaches.sound)
      fun x same => down x (reaches.down x same) reaches.sound
  cases f with
  | next next => cases o <;> exact h'
  | closedCallee x => cases o <;> exact h'
  | closer x => cases o <;> first | exact h' | exact quietly_note h' _
  | tryCatch next =>
    cases o with
    | thrown no e =>
      have way : (read s.trace).way = .throws no e := by
        have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
        exact mid.at_.1
      refine quietly_emit (e := .caught no) h' ?_
      simp [Allowed, runsOnlyOpenCode, Now.before, way]
    | _ => exact h'
  | guard id kind owed => exact quietly_guard inStep h mode stack
  | cleaning id kind owed out errors => exact quietly_cleaning inStep h mode stack
  | callee id =>
    exact left rfl rfl rfl (others rfl rfl fun x down _ => by simpa [goesDown] using down)
  | handle id key clause =>
    exact left rfl rfl rfl (others rfl rfl fun x down _ => by simpa [goesDown] using down)
  | replacement id =>
    exact left rfl rfl rfl (others rfl rfl fun x down _ => by simpa [goesDown] using down)
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Quietly (if to = some id then _ else _)
        split
        · exact quietly_recovered _ h' (reaches_of_good inStep mode stack rfl)
        · rename_i other
          exact left rfl rfl rfl (by rintro x same; obtain rfl := Out.leave.inj same; exact other)
      | _ =>
        exact left rfl rfl rfl
          (by rintro x same; obtain rfl := Out.leave.inj same; simp [Exit.target])
    | _ => exact left rfl rfl rfl (by simp)
  | clause id =>
    have reaches := reaches_of_good inStep mode stack rfl
    have answered : Quietly (State.emit { s with stack := k } [.answered id (why o)]) :=
      quietly_ends h' rfl (not_isStuck reaches.at_.2 rfl)
    cases o with
    | leave x => exact answered
    | _ =>
      refine quietly_look answered fun x way => ?_
      rw [read_emit] at way
      have := reaches.at_.1.symm.trans way
      simp [Way.after] at this
  | tryFinally id cleanup tail =>
    have reaches := reaches_of_good inStep mode stack rfl
    exact quietly_ends (e := .clean id .plain (why o)) h' rfl (not_isStuck reaches.at_.2 rfl)
  | inFinally id out tail =>
    have ends (how : Ending) :
        Quietly (State.emit { s with stack := k } [.left id .plain how]) := by
      refine left rfl rfl rfl (others rfl rfl fun x down sound => ?_)
      cases out <;> simp_all [goesDown, isSound]
    show Quietly (endFinally _ id out tail o)
    unfold endFinally
    cases o <;> cases tail <;> exact ends _

/-! ## Code runs -/

/-- Code that runs may go on, open a block or start the run. -/
theorem quietly_runs {s : State} {e : Event} (h : Quietly s) (runs : (read s.trace).way = .runs)
    (goesOn : (match e with | .start | .code _ | .enter .. => true | _ => false) = true) :
    Quietly (s.emit [e]) := by
  refine quietly_emit h ?_
  cases e <;> simp at goesOn <;> simp [Allowed, runsOnlyOpenCode, Now.before, runs]

/-- An event for which the code asks a block above which nothing is closed. -/
theorem quietly_asks {s : State} {e : Event} {b : Id} {kind : Kind} (h : Quietly s)
    (mid : Mid s .runs [])
    (asks : (match e with
      | .asked b' => b' = b ∧ kind = .handler
      | .owned _ b' => b' = b ∧ kind = .scope
      | .stopped _ (some b') => b' = b ∧ kind = .recovery
      | _ => False))
    (reach : canReach (.body b kind) (layersOf s.stack) = true) : Quietly (s.emit [e]) := by
  rw [← mid.canReach] at reach
  refine quietly_emit h ?_
  have allowed (layer : Layer) (reach : canReach layer (read s.trace).layers = true) :
      (decide ((read s.trace).way = .runs) && (decide (Restart.byPlainFinally = .byPlainFinally) ||
        !isRestarted (read s.trace).layers) && (read s.trace).layers.contains layer &&
        (closedBy ((read s.trace).layers.takeWhile (· ≠ layer))).isNone) = true := by
    simpa [mid.at_.1, canReach] using reach
  cases e with
  | asked b' => obtain ⟨rfl, rfl⟩ := asks; exact allowed _ reach
  | owned r b' => obtain ⟨rfl, rfl⟩ := asks; exact allowed _ reach
  | stopped reason to =>
    cases to with
    | none => exact absurd asks id
    | some b' => obtain ⟨rfl, rfl⟩ := asks; exact allowed _ reach
  | _ => exact absurd asks id

theorem quietly_start {s : State} (h : Quietly s) (mid : Mid s .runs []) (breaks : Option Err)
    (opens : Option (Id × (Val → Prog))) {by_ : By}
    (ends : by_.endsRun = true := by rfl) : Quietly (s.start breaks opens by_) := by
  have way := mid.at_.1
  unfold start
  split
  · exact quietly_refuse h mid nothing_isBlock (by assumption)
  · exact quietly_look h fun x leaves => by simp [way] at leaves
  · rename_i e free _ _
    refine quietly_emit (s := { s with fresh := s.fresh + 1 }) h ?_
    have looks : canLook (read s.trace).layers = true := mid.canLook.trans free
    rcases By.either ends with rfl | rfl <;>
      simp [Allowed, runsOnlyOpenCode, Now.before, way, looks]
  · rename_i open_ _ _
    refine quietly_emit (s := { s with fresh := s.fresh + 1 }) h ?_
    have none : closedBy (read s.trace).layers = none := by
      rw [mid.closedBy]
      cases sought : seek (fun _ => false) false none s.stack with
      | refused x => exact absurd sought (open_ x)
      | nothing found => exact closedBy_of_nothing mid.sound sought
      | found f found => exact absurd sought (nothing_found _ _ _ _ _)
    simp [Allowed, runsOnlyOpenCode, Now.before, way, none]

theorem quietly_throw_running {s : State} (h : Quietly s) (mid : Mid s .runs []) (e : Err)
    (by_ : By) (inRun : by_.endsRun = false) (plain : isRefusal e by_ = false) :
    Quietly (s.throw e by_) := quietly_throw h (.inl mid.at_.1) inRun plain

theorem quietly_stop {s : State} (h : Quietly s) (mid : Mid s .runs []) (reason : Stop) :
    Quietly (s.stop reason) := by
  unfold stop
  dsimp only
  split
  · refine quietly_refuse h mid ?_ (by assumption)
    intro f; cases f <;> simp [Frame.isBlock]
  · exact quietly_asks h mid ⟨rfl, rfl⟩
      (canReach_of_found (fun _ => ⟨_, rfl⟩) mid.sound (by assumption))
  · rename_i nothing_
    refine quietly_emit h ?_
    have none := mid.closedBy.trans (closedBy_of_nothing mid.sound nothing_)
    simp [Allowed, runsOnlyOpenCode, Now.before, mid.at_.1, none]
  · exact quietly_throw_running h mid _ _ (by simp) rfl

/-- Outside cleanup the run ends there, and in cleanup it is an error of the code. -/
theorem quietly_unanswered {s : State} (h : Quietly s) (mid : Mid s .runs []) :
    Quietly s.unanswered := by
  unfold unanswered
  split
  · exact quietly_start h mid _ none
  · exact quietly_throw_running h mid _ _ (by simp) rfl

theorem quietly_ask {s : State} (h : Quietly s) (mid : Mid s .runs []) (key : Nat) (v : Val) :
    Quietly (s.ask key v) := by
  unfold ask
  dsimp only
  split
  · refine quietly_refuse h mid ?_ (by assumption)
    intro f; cases f <;> simp [Frame.isBlock]
  · exact quietly_asks (e := .asked _) h mid ⟨rfl, rfl⟩
      (canReach_of_found (fun _ => ⟨_, rfl⟩) mid.sound (by assumption))
  · exact quietly_unanswered h mid

/-- A request for the nearest scope reaches it, or it changes nothing for the claim. -/
theorem quietly_reserve {s : State} (h : Quietly s) (mid : Mid s .runs []) {next : Id → State}
    (goes : ∀ id, canReach (.body id .scope) (layersOf s.stack) = true → Quietly (next id)) :
    Quietly (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · refine quietly_refuse h mid ?_ (by assumption)
    intro f; cases f <;> simp [Frame.isBlock]
  · rename_i id kind owed found sought
    obtain ⟨_, _, same, _⟩ := visible_of_found (fun f => by
      cases f with
      | guard id kind => cases kind <;> simp
      | _ => simp) mid.sound sought
    obtain ⟨rfl, rfl, rfl⟩ := Frame.guard.inj same
    exact goes _ (canReach_of_found (fun _ => ⟨_, rfl⟩) mid.sound sought)
  · exact quietly_unanswered h mid

theorem quietly_begin {s : State} (h : Quietly s) (mid : Mid s .runs []) (breaks : Option Err)
    (p : Prog) : Quietly (s.begin breaks p) := by
  cases p with
  | host => exact quietly_start h mid breaks none
  | acquire release => exact quietly_reserve h mid fun _ _ => quietly_start h mid breaks _
  | finalizer cleanup =>
    exact quietly_reserve h mid fun id reach =>
      quietly_asks (s := s) (e := .owned s.fresh id) h mid ⟨rfl, rfl⟩ reach
  | stop reason => exact quietly_stop h mid reason
  | ask key v => exact quietly_ask h mid key v
  | raise e => exact quietly_throw_running h mid e _ (by simp) (by simp [isRefusal])
  | code label => exact quietly_runs (e := .code label) h mid.at_.1 rfl
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    exact quietly_runs (s := { s with fresh := s.fresh + 1 }) (e := .enter _ _) h mid.at_.1 rfl
  | _ => exact h

/-! ## The host answers, and the run ends -/

theorem quietly_answer {s : State} {step : Id} {opens : Option (Id × (Val → Prog))}
    (h : Quietly s) (mid : Mid s (.waits step) [])
    (reach : ∀ scope release, opens = some (scope, release) →
      canReach (.body scope .scope) (layersOf s.stack) = true) (reply : Reply) :
    Quietly (s.answer step opens reply) := by
  cases reply with
  | pending => exact h
  | ok v =>
    have ended : Quietly (s.emit [.ended step (.ok v)]) := quietly_free h _ rfl
    have mid : Mid (s.emit [.ended step (.ok v)]) .runs [] :=
      mid_event (frame := none) (layer := none) mid rfl rfl mid.sound rfl s.mode
    cases opens with
    | none => exact quietly_look ended fun x way => by simp [mid.at_.1] at way
    | some pair =>
      have owned := quietly_asks (e := .owned step pair.1) ended mid ⟨rfl, rfl⟩ (reach _ _ rfl)
      refine quietly_look (s := { State.emit (s.emit [.ended step (.ok v)]) [.owned step pair.1]
        with stack := own pair.1 ⟨step, pair.2 v⟩ s.stack }) owned fun x way => ?_
      have := (mid_own mid pair.1 step (job := ⟨step, pair.2 v⟩) rfl s.mode).at_.1.symm.trans way
      simp at this
  | fail e =>
    have ended : Quietly (s.emit [.ended step (.fail e)]) := quietly_free h _ rfl
    have mid : Mid (s.emit [.ended step (.fail e)]) (.fails e .host) [] :=
      mid_event (frame := none) (layer := none) mid rfl rfl mid.sound rfl s.mode
    have throws := quietly_throw ended (.inr mid.at_.1) (by simp) (by simp [isRefusal])
    unfold answer
    dsimp only
    split
    · split
      · exact quietly_look ended fun x way => by simp [mid.at_.1] at way
      · exact quietly_look_passes throws (o := .thrown _ _)
          (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩))
    · exact throws

/-- When the run ends, every closed layer has ended too. -/
theorem quietly_settle {s : State} {o : Out} (h : Quietly s) (inStep : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = []) : Quietly (s.settle o) := by
  have settled := inStep_settle inStep mode stack
  have none : (read (s.settle o).trace).layers = [] := settled.1
  refine quietly_ends (e := .settled _ _) h rfl ?_
  unfold settle at none
  dsimp only at none
  rw [read_emit] at none
  have none : (read s.trace).reachEnd.layers = [] := none
  rw [none]; rfl

end State

/-! ## Every run -/

theorem ReachesScope.of_idle {s : State} (idle : Idle s) : ReachesScope s :=
  fun step _ _ wait => absurd wait (idle step _)

namespace State

/-- Only `acquireRelease` waits with an open, and then its scope is in reach. -/
theorem scope_begin {s : State} (idle : Idle s) (sound : isSound s.stack = true)
    (breaks : Option Err) (p : Prog) : ReachesScope (s.begin breaks p) := by
  have reserves {next : Id → State}
      (goes : ∀ id, canReach (.body id .scope) (layersOf s.stack) = true →
        ReachesScope (next id)) : ReachesScope (s.reserve next) := by
    unfold reserve
    dsimp only
    split
    · exact .of_idle ((s.quiet_refuse _).idle idle)
    · rename_i id kind owed found sought
      obtain ⟨_, _, same, _⟩ := visible_of_found (fun f => by
        cases f with
        | guard id kind => cases kind <;> simp
        | _ => simp) sound sought
      obtain ⟨rfl, rfl, rfl⟩ := Frame.guard.inj same
      exact goes _ (canReach_of_found (fun _ => ⟨_, rfl⟩) sound sought)
    · exact .of_idle (s.quiet_unanswered.idle idle)
  have starts (opens : Option (Id × (Val → Prog))) (reach : ∀ scope release,
      opens = some (scope, release) →
        canReach (.body scope .scope) (layersOf s.stack) = true) :
      ReachesScope (s.start breaks opens) := by
    unfold start
    split
    · exact .of_idle ((s.quiet_refuse _).idle idle)
    · exact .of_idle (idle_look _ _)
    · exact .of_idle fun _ _ => by simp [leave]
    · intro step scope release wait
      obtain ⟨_, same⟩ := Mode.wait.inj wait
      exact reach scope release same
  cases p with
  | host => exact starts none (by simp)
  | acquire release =>
    refine reserves fun id reach => starts _ ?_
    rintro _ _ same
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj same)
    exact reach
  | finalizer cleanup => exact reserves fun id _ => .of_idle ((s.quiet_finalize _ _).idle idle)
  | stop reason => exact .of_idle ((s.quiet_stop _).idle idle)
  | ask key v => exact .of_idle ((s.quiet_ask _ _).idle idle)
  | raise e => exact .of_idle (idle_throw _ _ _)
  | _ => exact .of_idle fun _ _ => by simp [begin, push, go, enter, emit]

theorem scope_answer {s : State} (h : ReachesScope s) (step : Id)
    (opens : Option (Id × (Val → Prog))) (reply : Reply) :
    ReachesScope (s.answer step opens reply) := by
  cases reply with
  | pending => exact h
  | ok v => cases opens <;> exact .of_idle (idle_look _ _)
  | fail e =>
    unfold answer
    dsimp only
    split
    · split <;> exact .of_idle (idle_look _ _)
    · exact .of_idle (idle_throw _ _ _)

end State

/-- One step of the machine keeps the invariant. -/
theorem closes_step {s : State} (h : Closes s) (inStep : InStep s) (i : Input) :
    Closes (step i s) := by
  refine ⟨?_, distinct_step h.numbers i, ?_⟩
  all_goals
    have quietly := State.quietly_hear h.quietly i.cancel
    have numbers := (State.same_hear s i.cancel).numbered h.numbers
    have heard := fun ready => State.inStep_hear inStep ready i.cancel
    obtain ⟨mode, stack, _⟩ := State.hear_same s i.cancel
    have scope : ReachesScope (s.hear i.cancel) := by
      unfold ReachesScope; rw [mode, stack]; exact h.scope
    unfold step
    split
  · exact h.quietly
  · rename_i p ready
    obtain ⟨_, _, mid⟩ : s.trace = [] ∧ s.stack = [] ∧ Mid s .runs [] := by
      simpa [InStep, ready] using inStep
    split
    · exact State.quietly_look quietly fun x way => by
        simp [(State.mid_hear mid i.cancel).at_.1] at way
    · exact State.quietly_runs (e := .start) h.quietly mid.at_.1 rfl
  · rename_i p run
    have good := heard (by simp [run])
    rw [run] at mode
    simp only [InStep, mode] at good
    exact State.quietly_begin quietly good.1 _ _
  · rename_i id opens wait
    have good := heard (by simp [wait])
    rw [wait] at mode
    simp only [InStep, mode] at good
    exact State.quietly_answer quietly good.1
      (fun scope_ release same => scope id scope_ release (same ▸ mode)) _
  · rename_i o out
    have good := heard (by simp [out])
    rw [out] at mode
    dsimp only
    split
    · exact State.quietly_settle quietly good mode (by assumption)
    · exact State.quietly_pass good quietly numbers mode (by assumption)
  · exact h.scope
  · split
    · exact .of_idle (State.idle_look _ _)
    · exact .of_idle fun _ _ => by simp [State.emit]
  · rename_i p run
    have good := heard (by simp [run])
    exact State.scope_begin (fun _ _ => by simp [mode, run]) good.isSound _ _
  · exact State.scope_answer scope _ _ _
  · rename_i o out
    have idle : Idle (s.hear i.cancel) := fun _ _ => by simp [mode, out]
    dsimp only
    split
    · exact .of_idle ((State.quiet_settle _ _).idle idle)
    · exact .of_idle ((State.quiet_pass _ _ _).idle fun _ _ => by simp [mode, out])

theorem closes_run (p : Prog) (world : List Input) : Closes (run p world) := by
  have from_ : ∀ s, Closes s → InStep s →
      Closes (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h _ => h
    | cons i rest ih => exact fun _ h inStep => ih _ (closes_step h inStep i) (inStep_step inStep i)
  exact from_ _ ⟨rfl, distinct_run p [], .of_idle fun _ _ => by simp [start]⟩ (inStep_run p [])

/-- C1b. After any exit, no code outside its cleanup comes back to life, unless a plain `finally`
makes JavaScript replace the close. -/
theorem closesQuietly_always : C1b := fun p world => (closes_run p world).quietly

/-- The part of C3 that asks the same once the runner has seen a cancellation. -/
theorem closesQuietly_once_seen :
    Always (follow fun before e _ _ => !before.seen || runsOnlyOpenCode .byPlainFinally before e) :=
  fun p world => follow_mono (fun _ _ _ _ h => by simp [h]) (closesQuietly_always p world)

end Cringle.Tracked
