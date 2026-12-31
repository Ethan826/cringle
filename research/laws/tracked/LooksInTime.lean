import CaughtErrors
import ChecksAhead
/-! The proof of C3: once the runner can see a cancellation, it looks at the next checkpoint and
starts no step, and it looks at no other moment than C3 allows.

`OnTime` says that the trace so far is right, and that no step is under way unless the machine
waits for one. Each rule of the machine keeps it. Most rules record events after which C3
asks for no look. A rule that records a checkpoint then calls `look`, and the machine looks from its
stack exactly where C3 asks for it from the layers of the reader (`Mid.canLook`). One fact is
kept beside it: the library has caught each error that a block keeps (CaughtErrors.lean), so
nothing comes between the end of such a block and the look. -/
namespace Cringle.Tracked

/-- Where the runner looks. -/
def State.canSee (s : State) (o : Out) : Prop :=
  s.aborted.isSome = true ∧ isFree s.stack = true ∧ ∀ x, o ≠ .leave x

/-- The invariant between two steps, beside `InStep` and `KeepsCaught`. -/
def OnTime (s : State) : Prop :=
  -- Nothing has happened, and `InStep` says that the trace is empty.
  (∃ p, s.mode = .ready p) ∨ Calm s.trace ∨
    Timely s.trace ∧ ∃ step opens, s.mode = .wait step opens

/-! ## Where the machine looks, the reader says that it must -/

theorem mustLook_mid {s : State} {way : Way} {numbers : List Nat} (h : Mid s way numbers)
    (must : mustLook (read s.trace) = true) :
    s.aborted.isSome = true ∧ isFree s.stack = true := by
  simp only [mustLook, Bool.and_eq_true] at must
  exact ⟨h.canceled ▸ must.1.1, h.canLook ▸ must.1.2⟩

/-- Where no closed code is on top, `reachEnd` starts no exit. -/
theorem reachEnd_way {now : Now} (open_ : ∀ x rest, now.layers ≠ .closed x :: rest) :
    now.reachEnd.way = now.way ∨ now.reachEnd.way = .runs := by
  unfold Now.reachEnd
  dsimp only
  split
  · exact absurd (by assumption) (open_ _ _)
  all_goals repeat' split
  all_goals first | exact .inl rfl | exact .inr rfl

/-- While an exit goes on, the runner need not look, although the reader may lag behind. -/
theorem mustLook_leaving {s : State} {x : Exit} (h : Leaving s x) :
    mustLook (read s.trace) = false := by
  refine Bool.eq_false_iff.mpr fun must => ?_
  simp only [mustLook, Bool.and_eq_true] at must
  have open_ : ∀ y rest, (read s.trace).layers ≠ .closed y :: rest := fun y rest layers => by
    simp [canLook, layers] at must
  rcases reachEnd_way open_ with same | runs
  · simp [same.symm.trans h.leaves.1] at must
  · exact absurd (h.leaves.1.symm.trans runs) (by simp)

namespace State

theorem canSee_of_passes {s : State} {o : Out} (h : Passes s o)
    (must : mustLook (read s.trace) = true) : s.canSee o := by
  cases o with
  | value v => exact ⟨(mustLook_mid h.1 must).1, (mustLook_mid h.1 must).2, by simp⟩
  | thrown no e =>
    have mid : Mid s (.throws no e) [no] := h
    exact ⟨(mustLook_mid mid must).1, (mustLook_mid mid must).2, by simp⟩
  | leave x => exact absurd must (by rw [mustLook_leaving h]; simp)

/-! ## A look -/

theorem look_sees {s : State} {o : Out} (h : s.canSee o) :
    (s.look o).trace = s.trace ++ [.seen] := by
  obtain ⟨canceled, free, stays⟩ := h
  obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp canceled
  cases o with
  | leave x => exact absurd rfl (stays x)
  | _ => simp [look, aborted, free, emit, leave]

theorem look_rests {s : State} {o : Out} (h : ¬ s.canSee o) : (s.look o).trace = s.trace := by
  rcases look_trace s o with same | ⟨_, sees⟩
  · exact same
  · exact absurd sees h

/-- A checkpoint, what is recorded with it, and the look. -/
theorem calm_checkpoint {t : Trace} {c : Event} {records : Trace} {s : State} {o : Out}
    (h : Timely t) (awaited : Awaited t c) (is : isCheckpoint c = true)
    (only : Records c records) (trace : s.trace = t ++ c :: records)
    (must : mustLook (read (t ++ [c])) = true → s.canSee o) : Calm (s.look o).trace := by
  by_cases sees : s.canSee o
  · rw [look_sees sees, trace]
    exact h.looked awaited is only
  · rw [look_rests sees, trace]
    exact h.recorded awaited is only (Bool.eq_false_iff.mpr (sees ∘ must))

theorem calm_look_running {s : State} (h : Calm s.trace) (runs : (read s.trace).way = .runs)
    (o : Out) : Calm (s.look o).trace := by
  rcases look_trace s o with same | ⟨same, _⟩ <;> rw [same]
  · exact h
  · exact h.look runs

/-! ## Errors and reports -/

theorem calm_notice {s : State} (h : Calm s.trace) (no : Nat) : Calm (s.notice no).trace := by
  unfold notice
  split
  · exact h
  · exact h.plain rfl

theorem calm_note {s : State} (h : Calm s.trace) (es : List (Nat × Err)) :
    Calm (s.note es).trace := by
  suffices ∀ s : State, Calm s.trace → Calm (es.foldl (fun s e => s.notice e.1) s).trace from
    this s h
  clear h
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun _ h => ih _ (calm_notice h _)

theorem calm_throw {s : State} (h : Calm s.trace) (e : Err) {by_ : By}
    (inRun : by_.endsRun = false) : Calm (s.throw e by_).trace :=
  h.plain (by cases by_ <;> first | rfl | exact Bool.noConfusion inRun)

theorem calm_report {s : State} (h : Calm s.trace) (x : Exit) (e : Err) :
    Calm ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x).trace := by
  have noted := calm_note (s := { s with fresh := s.fresh + 1 }.emit
    [.raised s.fresh e .library]) (h.plain rfl) [(s.fresh, e)]
  exact noted

/-! ## The end of a block -/

/-- Closing code is not free, so the runner does not look there. -/
theorem not_free_of_refused {want : Frame → Bool} {k : Stack} {x : Exit} {fromCleanup : Bool}
    {hidden : Option Id} (refused : seek want fromCleanup hidden k = .refused x) :
    isFree k = false := by
  cases free : isFree k with
  | false => rfl
  | true =>
    induction k generalizing fromCleanup hidden with
    | nil => simp [seek] at refused
    | cons f k ih =>
      have below : isFree k = true := by
        simp only [isFree, List.any_cons, Bool.not_or, Bool.and_eq_true] at free
        exact free.2
      unfold seek at refused
      split at refused <;> try exact ih refused below
      · simp [isFree] at free
      · simp [isFree] at free
      · split at refused
        · simp at refused
        · exact ih refused below

theorem calm_endBlock {s : State} {out : Out} (h : Calm (s.look out).trace) :
    Calm (s.endBlock out).trace := by
  have rests {x : Exit} (refused : seek (fun _ => false) false none s.stack = .refused x) :
      Calm s.trace := by
    rw [look_rests fun sees => Bool.false_ne_true
      ((not_free_of_refused refused).symm.trans sees.2.1)] at h
    exact h
  unfold endBlock
  split
  · exact calm_report (rests (by assumption)) _ _
  · exact calm_report (calm_note (rests (by assumption)) _) _ _
  · exact h

theorem calm_finish {s : State} {out : Out} {errors : List (Nat × Err)}
    (h : Calm (s.look out).trace) (caught : ∀ v, out = .value v → Caught s.noticed errors) :
    Calm (s.finish out errors).trace := by
  unfold finish
  split
  · rename_i v first more
    dsimp only
    split
    · rename_i free
      simp only [Bool.and_eq_true] at free
      obtain ⟨trace, stack, aborted⟩ := note_caught (caught v rfl)
      rw [look_sees ⟨free.1, free.2, by simp⟩] at h
      rw [look_sees ⟨aborted ▸ free.1, stack ▸ free.2, by simp⟩, trace]
      exact h
    · rename_i blind
      have rests (s' : State) (o : Out) (aborted : s'.aborted = s.aborted)
          (stack : s'.stack = s.stack) : ¬ s'.canSee o := by
        rintro ⟨a, b, _⟩
        exact blind (by rw [← aborted, ← stack, a, b]; rfl)
      rw [look_rests (rests s _ rfl rfl)] at h
      refine calm_endBlock ?_
      let whole : Err := .cleanup v ((first :: more).map (·.1))
      have same : ((s.throw whole .library).look (.thrown s.fresh whole)).trace =
          (s.throw whole .library).trace := look_rests (rests _ _ rfl rfl)
      exact same ▸ calm_throw h whole (by simp)
  · exact calm_endBlock h

theorem calm_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)} (h : Calm s.trace)
    (cleaned : Cleaned s (.cleaning id kind owed out errors))
    (caught : ∀ v, out = .value v → Caught s.noticed errors) :
    Calm (s.tidy id kind owed out errors).trace := by
  unfold tidy
  cases owed with
  | nil =>
    have is : isCheckpoint (.left id kind .finished) = true := by
      have := cleaned.sound
      cases kind <;> simp_all [isSound, isCheckpoint, Kind.isLibrarys]
    refine calm_finish (calm_checkpoint h.toTimely (.inl h.idle) is (.inl rfl) rfl ?_) caught
    intro must
    have passes := tidied cleaned
    unfold Tidied at passes
    split at passes
    · exact ⟨(mustLook_mid passes.2 must).1, (mustLook_mid passes.2 must).2, by simp⟩
    · exact canSee_of_passes passes must
  | cons job rest =>
    show Calm (s.emit (job.resource.toList.map (.release · id))).trace
    cases job.resource with
    | none => simpa [emit] using h
    | some r => exact h.plain rfl

/-! ## An outcome goes through one frame -/

theorem calm_recovered {s : State} {id : Id} {selects : Stop → Pick} {next : Stop → Prog}
    {reason : Stop} {x : Exit} (pick : Pick) (h : Calm s.trace)
    (reaches : Reaches s (.recover id selects next) (.leave x)) :
    Calm (s.recovered id reason pick next).trace := by
  have mid := mid_closed reaches
  have sees (o : Out) (stays : ∀ x, o ≠ .leave x)
      (must : mustLook (read (s.trace ++ [.closed id])) = true) :
      (s.emit [.closed id]).canSee o :=
    ⟨(mustLook_mid mid must).1, (mustLook_mid mid must).2, stays⟩
  have looked : Calm ((s.emit [.closed id]).look (.value 0)).trace :=
    calm_checkpoint h.toTimely (.inl h.idle) rfl (.inl rfl) rfl (sees _ (by simp))
  have rests (blind : ¬ (s.emit [.closed id]).canSee (.value 0)) :
      Calm (s.emit [.closed id]).trace := look_rests blind ▸ looked
  unfold recovered
  dsimp only
  split
  · refine calm_endBlock (calm_checkpoint (c := .closed id) (records := [.raised _ _ .code])
      h.toTimely (.inl h.idle) rfl (.inr ⟨_, rfl, rfl, rfl⟩)
      (by simp only [throw, emit, List.append_assoc]; rfl) ?_)
    exact fun must => sees (.thrown _ _) (by simp) must
  · rename_i refused
    exact calm_report (rests fun ⟨_, free, _⟩ => by simp [not_free_of_refused refused] at free) _ _
  · exact looked
  · rename_i unlooked
    refine Calm.plain (e := .enter _ _) (rests ?_) rfl
    rintro ⟨canceled, free, _⟩
    obtain ⟨reason', aborted⟩ := Option.isSome_iff_exists.mp canceled
    exact unlooked _ aborted free

theorem calm_pass {s : State} {o : Out} {f : Frame} {k : Stack} (inStep : InStep s)
    (h : Calm s.trace) (keeps : KeepsCaught s) (mode : s.mode = .out o)
    (stack : s.stack = f :: k) : Calm ({ s with stack := k }.pass o f).trace := by
  cases f with
  | closer x => cases o <;> first | exact h | exact calm_note (s := { s with stack := k }) h _
  | tryCatch next => cases o <;> first | exact h | exact h.plain rfl
  | guard id kind owed =>
    have opens := opens_guard inStep mode stack
    have stack_ := stack_catchOut { s with stack := k } o
    have reaches := reaches_of_good inStep mode stack rfl
    have caught : Calm (catchOut { s with stack := k } o).trace := by
      cases o <;> first | exact h | exact calm_notice (s := { s with stack := k }) h _
    have cleans := caught.plain (e := .clean id kind (why o)) rfl
    suffices Calm (((catchOut { s with stack := k } o).emit [.clean id kind (why o)]).tidy
      id kind owed o []).trace by cases o <;> exact this
    have sound := reaches.sound
    cases kind with
    | «scope» =>
      refine calm_tidy cleans (cleaned_scope opens ?_) fun _ _ _ m => absurd m List.not_mem_nil
      rw [stack_]
      have down : ∀ x, o = .leave x → goesDown x k = true := fun x same => by
        simpa [goesDown] using reaches.down x same
      cases o <;> simp_all [isSound, Kind.isLibrarys]
    | «ensuring» =>
      match owed, sound with
      | [⟨none, cleanup⟩], _ => simpa [tidy, push, go, emit] using cleans
    | _ => simp [isSound] at sound
  | cleaning id kind owed out errors =>
    obtain ⟨s', errors', cleaned, same, ⟨caught, trace, all⟩, listed⟩ :=
      cleaned_piece_listed inStep mode stack
    rw [same]
    refine calm_tidy ?_ cleaned (listed ?_)
    · rw [trace]
      suffices ∀ (caught t : Trace), Calm t → (∀ e ∈ caught, ∃ no, e = .noticed no) →
          Calm (t ++ caught) from this caught _ h all
      intro caught
      induction caught with
      | nil => intro t h _; simpa using h
      | cons e es ih =>
        intro t h all
        obtain ⟨no, rfl⟩ := all e (by simp)
        simpa using ih _ (h.plain (e := .noticed no) rfl) fun e m => all e (by simp [m])
    · rintro v rfl e m
      exact keeps e (by rw [stack]; exact List.mem_append.mpr (.inl m))
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Calm (if to = some id then _ else _ : State).trace
        split
        · exact calm_recovered _ h (reaches_of_good inStep mode stack rfl)
        · exact h.plain rfl
      | _ => exact h.plain rfl
    | _ => exact h.plain rfl
  | clause id =>
    have passes := passes_answered inStep mode stack
    have answered (is : isCheckpoint (.answered id (why o)) = true) :
        Calm ((State.emit { s with stack := k } [.answered id (why o)]).look o).trace :=
      calm_checkpoint h.toTimely (.inl h.idle) is (.inl rfl) rfl (canSee_of_passes passes)
    cases o with
    | leave x => exact h.plain rfl
    | _ => exact answered rfl
  | inFinally id out tail =>
    show Calm (endFinally _ id out tail o).trace
    unfold endFinally
    cases o <;> cases tail <;> exact h.plain rfl
  | next | closedCallee => cases o <;> exact h
  | _ => exact h.plain rfl

/-! ## Code runs -/

/-- A step starts only where the runner need not look, and it knows whether it is shielded. -/
theorem onTime_start {s : State} (h : Calm s.trace) (mid : Mid s .runs []) (breaks : Option Err)
    (opens : Option (Id × (Val → Prog))) {by_ : By}
    (ends : by_.endsRun = true := by rfl) : OnTime (s.start breaks opens by_) := by
  have way := mid.at_.1
  have awaited : isAwaited (read s.trace) (.began s.fresh opens.isSome (!isFree s.stack)) = true :=
    isAwaited_of_noStep h.idle _
  unfold start
  split
  · exact .inr (.inl (calm_report h _ _))
  · exact .inr (.inl (calm_look_running h way _))
  · rename_i e _ _ unlooked
    have canceled : (read s.trace).canceled = none := by
      rw [mid.canceled]
      cases same : s.aborted with
      | none => rfl
      | some reason => exact (unlooked reason same).elim
    refine .inr (.inl ⟨h.toTimely.snoc (e := .raised s.fresh e by_) ?_ ?_ ?_ ?_,
      Awaited.react (.inl h.idle) ?_⟩)
    · rcases By.either ends with rfl | rfl <;> simp [looksWhenDue, Now.before, canceled]
    · simp [isTimely]
    · exact isAwaited_of_noStep h.idle _
    all_goals simp
  · rename_i unlooked
    refine .inr (.inr ⟨h.toTimely.snoc ?_ (by simp [isTimely]) awaited (by simp), _, _, rfl⟩)
    have blind : mustLook (read s.trace) = false := by
      cases must : mustLook (read s.trace) with
      | false => rfl
      | true =>
        obtain ⟨canceled, free⟩ := mustLook_mid mid must
        obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp canceled
        exact (unlooked reason aborted free).elim
    simp [looksWhenDue, Now.before, blind, mid.canLook]

theorem onTime_unanswered {s : State} (h : Calm s.trace) (mid : Mid s .runs []) :
    OnTime s.unanswered := by
  unfold unanswered
  split
  · exact onTime_start h mid _ none
  · exact .inr (.inl (calm_throw h _ (by simp)))

theorem onTime_reserve {s : State} (h : Calm s.trace) (mid : Mid s .runs []) {next : Id → State}
    (goes : ∀ id, OnTime (next id)) : OnTime (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact .inr (.inl (calm_report h _ _))
  · exact goes _
  · exact onTime_unanswered h mid

theorem onTime_begin {s : State} (h : Calm s.trace) (mid : Mid s .runs []) (breaks : Option Err)
    (p : Prog) : OnTime (s.begin breaks p) := by
  cases p with
  | host => exact onTime_start h mid breaks none
  | acquire release => exact onTime_reserve h mid fun _ => onTime_start h mid breaks _
  | finalizer cleanup => exact onTime_reserve h mid fun _ => .inr (.inl (h.plain rfl))
  | stop reason =>
    refine .inr (.inl ?_)
    unfold begin stop
    dsimp only
    split <;> first
      | exact calm_report h _ _
      | exact calm_throw h _ (by simp)
      | exact h.plain rfl
  | ask key v =>
    unfold begin ask
    dsimp only
    split
    · exact .inr (.inl (calm_report h _ _))
    · exact .inr (.inl (h.plain rfl))
    · exact onTime_unanswered h mid
  | raise e => exact .inr (.inl (calm_throw h _ (by simp)))
  | code | call | handle | recover | tryFinally | ensuring | «scoped» =>
    exact .inr (.inl (h.plain rfl))
  | _ => exact .inr (.inl h)

/-! ## The host answers -/

/-- The end of a step is a checkpoint. The owner of a new resource or the error of the step is
recorded before the look. -/
theorem calm_answer {s : State} {step : Id} {opens : Option (Id × (Val → Prog))} {reply : Reply}
    (h : Timely s.trace) (mid : Mid s (.waits step) []) (answered : reply ≠ .pending) :
    Calm (s.answer step opens reply).trace := by
  have awaited (reply : Reply) : Awaited s.trace (.ended step reply) :=
    .inr ⟨step, reply, mid.at_.1, rfl⟩
  cases reply with
  | pending => exact absurd rfl answered
  | ok v =>
    have mid : Mid (s.emit [.ended step (.ok v)]) .runs [] :=
      mid_event (frame := none) (layer := none) mid rfl rfl mid.sound rfl s.mode
    cases opens with
    | none =>
      exact calm_checkpoint h (awaited _) rfl (.inl rfl) rfl fun must =>
        ⟨(mustLook_mid mid must).1, (mustLook_mid mid must).2, by simp⟩
    | some pair =>
      have own := mid_own mid pair.1 step (job := ⟨step, pair.2 v⟩) rfl s.mode
      refine calm_checkpoint (records := [.owned step pair.1]) h (awaited _) rfl
        (.inr ⟨_, rfl, rfl, rfl⟩) (List.append_assoc _ [_] [_]) fun must => ?_
      have must : mustLook (read ((s.emit [.ended step (.ok v)]).emit
          [.owned step pair.1]).trace) = true := by rw [read_emit]; exact must
      exact ⟨(mustLook_mid own must).1, (mustLook_mid own must).2, by simp⟩
  | fail e =>
    have mid : Mid (s.emit [.ended step (.fail e)]) (.fails e .host) [] :=
      mid_event (frame := none) (layer := none) mid rfl rfl mid.sound rfl s.mode
    unfold answer
    dsimp only
    split
    · split
      · exact calm_checkpoint h (awaited _) rfl (.inl rfl) rfl fun must =>
          ⟨(mustLook_mid mid must).1, (mustLook_mid mid must).2, by simp⟩
      · exact calm_checkpoint (records := [.raised s.fresh e .host]) h (awaited _) rfl
          (.inr ⟨_, rfl, rfl, rfl⟩) (by simp [throw, emit]) fun must =>
          ⟨(mustLook_mid mid must).1, (mustLook_mid mid must).2, by simp⟩
    · rename_i unlooked
      refine calm_throw (h.checkpoint (awaited _) rfl (Bool.eq_false_iff.mpr fun must => ?_)) _
        (by simp)
      obtain ⟨canceled, free⟩ := mustLook_mid mid must
      obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp canceled
      exact unlooked reason aborted free

theorem hear_trace (s : State) (cancel : Option Err) :
    (s.hear cancel).trace = s.trace ∨ ∃ reason, (s.hear cancel).trace = s.trace ++ [.cancel reason]
    := by
  unfold hear
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

end State

/-! ## Every run -/

/-- One step of the machine keeps the invariant. -/
theorem onTime_step {s : State} (h : OnTime s) (inStep : InStep s) (keeps : KeepsCaught s)
    (i : Input) : OnTime (step i s) := by
  have calm (ready : ∀ p, s.mode ≠ .ready p) (wait : ∀ id opens, s.mode ≠ .wait id opens) :
      Calm (s.hear i.cancel).trace := by
    have now : Calm s.trace := by
      rcases h with ⟨p, mode⟩ | calm | ⟨_, id, opens, mode⟩
      · exact absurd mode (ready p)
      · exact calm
      · exact absurd mode (wait id opens)
    rcases State.hear_trace s i.cancel with same | ⟨reason, same⟩ <;> rw [same]
    · exact now
    · exact now.cancel reason
  have heard := fun ready => State.inStep_hear inStep ready i.cancel
  obtain ⟨mode, stack, _⟩ := State.hear_same s i.cancel
  unfold step
  split
  · exact h
  · rename_i p ready
    obtain ⟨trace, stack, mid⟩ : s.trace = [] ∧ s.stack = [] ∧ Mid s .runs [] := by
      simpa [InStep, ready] using inStep
    refine .inr (.inl ?_)
    split
    · rename_i reason aborted
      have canceled : (s.hear i.cancel).trace = [.cancel reason] := by
        have none : s.aborted = none := by rw [← mid.canceled, trace]; rfl
        unfold State.hear at aborted ⊢
        split
        · simp_all [State.emit]
        · simp_all
      rw [State.look_sees ⟨by simp [aborted], by simp [(State.hear_same s _).2.1, stack, isFree],
        by simp⟩, canceled]
      refine ⟨⟨by simp, rfl, ?_, ?_, rfl⟩,
        fun step => by simp [read, Now.before, Now.next, Now.look]⟩
      · simp [follow, looksWhenDue, isCheckpoint, Now.before]
      · exact (looksInTime_snoc [.cancel reason] .seen).mpr ⟨rfl, rfl⟩
    · show Calm (s.trace ++ [.start])
      rw [trace]
      exact ⟨⟨by simp, rfl, rfl, rfl, rfl⟩, fun step => by simp [read, Now.before, Now.next]⟩
  · rename_i p run
    have good := heard (by simp [run])
    rw [run] at mode
    simp only [InStep, mode] at good
    exact State.onTime_begin (calm (by simp [run]) (by simp [run])) good.1 _ _
  · rename_i id opens wait
    have good := heard (by simp [wait])
    rw [wait] at mode
    simp only [InStep, mode] at good
    have now : Timely s.trace := by
      rcases h with ⟨p, mode⟩ | calm | ⟨timely, _⟩
      · simp [wait] at mode
      · exact calm.toTimely
      · exact timely
    have timely : Timely (s.hear i.cancel).trace := by
      rcases State.hear_trace s i.cancel with same | ⟨reason, same⟩ <;> rw [same]
      · exact now
      · exact now.cancel reason
    by_cases pending : i.reply = .pending
    · rw [pending]
      exact .inr (.inr ⟨timely, _, _, mode⟩)
    · exact .inr (.inl (State.calm_answer timely good.1 pending))
  · rename_i o out
    have good := heard (by simp [out])
    rw [out] at mode
    have calm := calm (by simp [out]) (by simp [out])
    dsimp only
    refine .inr (.inl ?_)
    split
    · exact calm.plain rfl
    · exact State.calm_pass good calm (keepsCaught_hear keeps _) mode (by assumption)

theorem onTime_run (p : Prog) (world : List Input) : OnTime (run p world) := by
  have from_ : ∀ s, OnTime s → InStep s → KeepsCaught s →
      OnTime (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h _ _ => h
    | cons i rest ih =>
      exact fun _ h inStep keeps =>
        ih _ (onTime_step h inStep keeps i) (inStep_step inStep i) (keepsCaught_step keeps i)
  exact from_ _ (.inl ⟨p, rfl⟩) (inStep_run p []) (keepsCaught_run p [])

/-- C3. Once the runner can see a cancellation, it looks at the next checkpoint outside cleanup.
It starts no step then. From the look on only cleanup runs, unless a plain `finally` makes
JavaScript replace the close. The runner looks only while code runs or right after a checkpoint,
and between the start of a step and its end only a cancellation can happen. -/
theorem looksInTime_always : C3 := by
  have quiet := closesQuietly_once_seen
  suffices ∀ p world, startsWell (run p world).trace = true ∧
      follow looksWhenDue (run p world).trace = true ∧
      looksInTime (run p world).trace = true ∧ awaitsSteps (run p world).trace = true from
    ⟨fun p world => (stopsWhenCanceled_iff _).mpr
      ⟨(this p world).1, quiet p world, (this p world).2.1⟩,
      fun p world => (this p world).2.2.1, fun p world => (this p world).2.2.2⟩
  intro p world
  have of_timely {t : Trace} (h : Timely t) : startsWell t = true ∧
      follow looksWhenDue t = true ∧ looksInTime t = true ∧ awaitsSteps t = true :=
    ⟨h.starts, h.stops, h.looks, h.awaits⟩
  rcases onTime_run p world with ⟨q, ready⟩ | calm | ⟨timely, _⟩
  · have empty : (run p world).trace = [] := by
      have inStep := inStep_run p world
      simp only [InStep, ready] at inStep
      exact inStep.1
    rw [empty]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact of_timely calm.toTimely
  · exact of_timely timely

end Cringle.Tracked
