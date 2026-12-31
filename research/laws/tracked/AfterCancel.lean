import Unwinds
/-! Facts about a run after its caller has canceled. None of them is about a certain kind of
program, so other proofs can use them.

`aborted_step` says that a step changes what the runner knows of the cancellation only when it
hears of one. `getsToFrame` says that an outcome gets down to the frame that the code ran above.
`look_leaves` says that a checkpoint outside cleanup and closing then turns a value or an error
into an exit. -/
namespace Cringle.Tracked.Canceled

/-! ## The cancellation stays -/

/-- A rule that leaves the cancellation alone. -/
def SameCancel (s s' : State) : Prop := s'.aborted = s.aborted

theorem aborted_note (s : State) (es : List (Nat × Err)) : (s.note es).aborted = s.aborted := by
  suffices ∀ s : State, (es.foldl (fun s e => s.notice e.1) s).aborted = s.aborted from this s
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun s => (ih _).trans (State.aborted_notice s _)

theorem aborted_report (s : State) (x : Exit) (e : Err) :
    SameCancel s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) := aborted_note _ _

theorem aborted_look (s : State) (o : Out) : SameCancel s (s.look o) := by
  unfold State.look; split <;> rfl

theorem aborted_endBlock (s : State) (o : Out) : SameCancel s (s.endBlock o) := by
  unfold State.endBlock
  split
  · exact aborted_report s _ _
  · exact (aborted_report _ _ _).trans (aborted_note s _)
  · exact aborted_look s _

theorem aborted_finish (s : State) (o : Out) (errors : List (Nat × Err)) :
    SameCancel s (s.finish o errors) := by
  unfold State.finish
  split
  · dsimp only
    split
    · exact (aborted_look _ _).trans (aborted_note s _)
    · exact aborted_endBlock (s.throw _ _) _
  · exact aborted_endBlock s _

theorem aborted_tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) : SameCancel s (s.tidy id kind owed out errors) := by
  cases owed with
  | nil => exact aborted_finish (s.emit _) _ _
  | cons => rfl

theorem aborted_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) : SameCancel s (s.recovered id reason pick next) := by
  unfold State.recovered
  dsimp only
  split
  · exact aborted_endBlock ((s.emit [.closed id]).throw _ _) _
  · exact aborted_report (s.emit [.closed id]) _ _
  · exact aborted_look (s.emit [.closed id]) _
  · rfl

theorem aborted_pass (s : State) (o : Out) (f : Frame) : SameCancel s (s.pass o f) := by
  cases f with
  | guard id kind owed =>
    cases o with
    | thrown no e => exact (aborted_tidy _ _ _ _ _ _).trans (State.aborted_notice s no)
    | _ => exact aborted_tidy (s.emit _) _ _ _ _ _
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact (aborted_tidy _ _ _ _ _ _).trans (State.aborted_notice s no)
      | _ => exact (aborted_tidy _ _ _ _ _ _).trans (aborted_note s _)
    | _ => cases out <;> exact aborted_tidy s _ _ _ _ _
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show SameCancel s (if to = some id then _ else _ : State)
        split
        · exact aborted_recovered s _ _ _ _
        · rfl
      | _ => rfl
    | _ => rfl
  | inFinally id out tail =>
    have rule : s.pass o (.inFinally id out tail) = s.endFinally id out tail o := by
      cases o <;> rfl
    rw [rule]
    unfold State.endFinally
    cases o <;> cases tail <;> rfl
  | clause id =>
    cases o with
    | leave => rfl
    | _ => exact aborted_look (s.emit _) _
  | closer x =>
    cases o with
    | thrown no e => exact aborted_note s _
    | _ => rfl
  | _ => cases o <;> rfl

theorem aborted_start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    {by_ : By} : SameCancel s (s.start breaks opens by_) := by
  unfold State.start
  split
  · exact aborted_report s _ _
  · exact aborted_look s _
  · rfl
  · rfl

theorem aborted_unanswered (s : State) : SameCancel s s.unanswered := by
  unfold State.unanswered
  split
  · exact aborted_start s _ _
  · rfl

theorem aborted_reserve (s : State) {next : Id → State} (goes : ∀ id, SameCancel s (next id)) :
    SameCancel s (s.reserve next) := by
  unfold State.reserve
  dsimp only
  split
  · exact aborted_report s _ _
  · exact goes _
  · exact aborted_unanswered s

theorem aborted_begin (s : State) (breaks : Option Err) (p : Prog) :
    SameCancel s (s.begin breaks p) := by
  cases p with
  | host => exact aborted_start s _ _
  | acquire release => exact aborted_reserve s fun _ => aborted_start s _ _
  | finalizer c => exact aborted_reserve s fun _ => rfl
  | stop reason =>
    show SameCancel s (s.stop reason)
    unfold State.stop
    dsimp only
    split
    · exact aborted_report s _ _
    all_goals rfl
  | ask key v =>
    show SameCancel s (s.ask key v)
    unfold State.ask
    dsimp only
    split
    · exact aborted_report s _ _
    · rfl
    · exact aborted_unanswered s
  | _ => rfl

theorem aborted_answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog)))
    (reply : Reply) : SameCancel s (s.answer step opens reply) := by
  cases reply with
  | pending => rfl
  | ok v => cases opens <;> exact aborted_look _ _
  | fail e =>
    unfold State.answer
    dsimp only
    split
    · split <;> exact aborted_look _ _
    · rfl

/-- **Until the run is over, a step changes the cancellation only when it hears of one.** -/
theorem aborted_step (i : Input) {s : State} (going : ¬ IsSettled s) :
    (step i s).aborted = (s.hear i.cancel).aborted := by
  unfold step
  split
  · rename_i mode; exact absurd (by simp [IsSettled, mode]) going
  · split
    · exact aborted_look _ _
    · rename_i mode _ still
      refine Eq.trans ?_ still.symm
      cases aborted : s.aborted <;> cases cancel : i.cancel <;>
        simp_all [State.hear, State.emit]
  · exact aborted_begin _ _ _
  · exact aborted_answer _ _ _ _
  · dsimp only
    split
    · rfl
    · exact aborted_pass _ _ _

theorem hear_canceled {s : State} (canceled : s.aborted.isSome) (cancel : Option Err) :
    s.hear cancel = s := by
  unfold State.hear
  split
  · simp_all
  · rfl

theorem hears {s : State} {cancel : Option Err} (arrives : cancel.isSome) :
    (s.hear cancel).aborted.isSome := by
  unfold State.hear
  split
  · rfl
  · rename_i other
    cases aborted : s.aborted with
    | none =>
      obtain ⟨reason, some_⟩ := Option.isSome_iff_exists.mp arrives
      exact absurd some_ (other _ aborted)
    | some _ => rfl

theorem settled_step {s : State} (over : IsSettled s) (i : Input) : step i s = s := by
  unfold step
  split
  · rfl
  all_goals rename_i mode; simp [IsSettled, mode] at over

/-- A canceled run stays canceled. -/
theorem canceled_step (i : Input) {s : State} (canceled : s.aborted.isSome) :
    (step i s).aborted.isSome := by
  by_cases over : IsSettled s
  · rw [settled_step over]; exact canceled
  · rw [aborted_step i over, hear_canceled canceled]; exact canceled

/-! ## Checkpoints -/

/-- An outcome is on its way, and it is not a value. So the code that waits for a value does not go
on. -/
def NoValue (s : State) : Prop := ∃ o, s.mode = .out o ∧ ∀ v, o ≠ .value v

/-- An exit is on its way. No `catch` takes that. -/
def Leaves (s : State) : Prop := ∃ x, s.mode = .out (.leave x)

theorem Leaves.noValue {s : State} (h : Leaves s) : NoValue s :=
  let ⟨x, mode⟩ := h
  ⟨.leave x, mode, fun _ => nofun⟩

/-- **A checkpoint stops a canceled program**, outside cleanup and closing. -/
theorem look_leaves {s : State} (canceled : s.aborted.isSome) (free : isFree s.stack = true)
    (o : Out) : Leaves (s.look o) := by
  obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp canceled
  unfold State.look
  rw [aborted, free]
  cases o with
  | value v => exact ⟨_, rfl⟩
  | thrown no e => exact ⟨_, rfl⟩
  | leave x => exact ⟨x, rfl⟩

theorem endBlock_leaves {s : State} (canceled : s.aborted.isSome) (free : isFree s.stack = true)
    (o : Out) : Leaves (s.endBlock o) := by
  unfold State.endBlock
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact look_leaves canceled free _

theorem finish_leaves {s : State} (canceled : s.aborted.isSome) (free : isFree s.stack = true)
    (o : Out) (errors : List (Nat × Err)) : Leaves (s.finish o errors) := by
  unfold State.finish
  split
  · dsimp only
    split
    · refine look_leaves ?_ ?_ _
      · rw [aborted_note]; exact canceled
      · rw [(State.same_note s _).stack]; exact free
    · exact endBlock_leaves (s := s.throw _ _) canceled free _
  · exact endBlock_leaves canceled free _

/-- In a canceled run, no step and no open starts outside cleanup and closing. An exit goes on. -/
theorem start_leaves {s : State} (canceled : s.aborted.isSome) (free : isFree s.stack = true)
    (breaks : Option Err) (opens : Option (Id × (Val → Prog))) {by_ : By} :
    Leaves (s.start breaks opens by_) := by
  obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp canceled
  unfold State.start
  rw [aborted, free]
  split
  · exact ⟨_, rfl⟩
  · exact look_leaves canceled free _
  · exact ⟨_, rfl⟩
  · simp_all

/-- In a canceled run, a request without an answer ends the program outside cleanup and closing. -/
theorem unanswered_leaves {s : State} (canceled : s.aborted.isSome)
    (free : isFree s.stack = true) : Leaves s.unanswered := by
  rw [State.unanswered_free free]
  exact start_leaves canceled free _ _

/-- In a canceled run, a recovery outside cleanup and closing does not run its replacement. -/
theorem recovered_leaves {s : State} (canceled : s.aborted.isSome) (free : isFree s.stack = true)
    (id : Id) (reason : Stop) (pick : Pick) (next : Stop → Prog) :
    Leaves (s.recovered id reason pick next) := by
  obtain ⟨why, aborted⟩ := Option.isSome_iff_exists.mp canceled
  unfold State.recovered
  dsimp only
  split
  · exact endBlock_leaves (s := (s.emit [.closed id]).throw _ _) canceled free _
  · exact ⟨_, rfl⟩
  · exact look_leaves (s := s.emit [.closed id]) canceled free _
  · rename_i other; exact absurd free (other _ aborted)

theorem stack_recovered {s : State} (canceled : s.aborted.isSome) (free : isFree s.stack = true)
    (id : Id) (reason : Stop) (pick : Pick) (next : Stop → Prog) :
    (s.recovered id reason pick next).stack = s.stack := by
  obtain ⟨why, aborted⟩ := Option.isSome_iff_exists.mp canceled
  unfold State.recovered
  dsimp only
  split
  · exact ((State.same_throw (s.emit [.closed id]) _ _).trans (State.same_endBlock _ _)).stack
  · exact (State.same_report (s.emit [.closed id]) _ _).stack
  · exact (State.same_look (s.emit [.closed id]) _).stack
  · rename_i other; exact absurd free (other _ aborted)

/-- Once the host has answered, an outcome is on its way. -/
theorem isOut_answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog))) {reply : Reply}
    (answers : reply ≠ .pending) : IsOut (s.answer step opens reply) := by
  cases reply with
  | pending => exact absurd rfl answers
  | ok v => cases opens <;> exact State.isOut_look _ _
  | fail e =>
    unfold State.answer
    dsimp only
    split
    · split <;> exact State.isOut_look _ _
    · exact ⟨_, rfl⟩

/-! ## Back to the frame -/

/-- An outcome comes to this frame, which may owe more by now. -/
structure AtFrame (f : Frame) (k : Stack) (s : State) : Prop where
  isOut : IsOut s
  distinct : Distinct (namesIn s.stack) s.fresh
  top : ∃ f' k', s.stack = f' :: k' ∧ LaterFrame EndsBelow (canAsk none k) f f' ∧
    Later EndsBelow k k'

/-- The outcome first goes through the frames that say who closes the rest. -/
theorem getsToFrame {f : Frame} {k : Stack} : ∀ (now : Stack) (s : State),
    Later EndsBelow (f :: k) now → IsOut s → s.stack = now →
      Distinct (namesIn s.stack) s.fresh → GetsTo (AtFrame f k) s := by
  intro now
  induction now with
  | nil => intro _ later; cases later
  | cons g now ih =>
    intro s later ⟨o, mode⟩ stack distinct
    have goesOn (below : Later EndsBelow (f :: k) now)
        (next : ∀ i, IsOut (step i s) ∧ (step i s).stack = now) : GetsTo (AtFrame f k) s :=
      .move fun i _ => ih _ below (next i).1 (next i).2 (distinct_step distinct i)
    cases later with
    | frame first below => exact .here ⟨⟨o, mode⟩, distinct, _, _, stack, first, below⟩
    | closer x below =>
      refine goesOn below fun i => ?_
      rw [step_out i mode stack]
      cases o with
      | thrown no e => exact ⟨State.isOut_leave _ _, (State.same_note _ _).stack⟩
      | _ => exact ⟨State.isOut_leave _ _, rfl⟩
    | closedCallee x below =>
      refine goesOn below fun i => ?_
      rw [step_out i mode stack]
      cases o <;> exact ⟨⟨_, rfl⟩, rfl⟩

end Cringle.Tracked.Canceled
