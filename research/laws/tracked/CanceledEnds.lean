import Regions
/-! **C1d.** A program that may loop ends once its caller cancels, if every step of the host ends
and the program is `Stoppable`: each round of a loop meets a checkpoint, all cleanup and every
clause is finite, and no plain `finally` is outside cleanup and clauses.

The proof goes by induction on what `Stoppable` says about the program (`endsCanceled`). Its
statement is about code of the program itself that starts after the cancellation. The code ends,
and if it `Looks`, its outcome is not a value. A loop starts another round only after a value, so
a round that starts after the cancellation is the last one.

The cancellation may also arrive in the middle of a round, after its last checkpoint. That round
may still return a value. The loop then starts one more round, and that round is the last one, so
`settlesInProgram` treats a loop that waits on the stack like any other code that waits there.

A cleanup or a clause may still have a plain `finally` that replaces a close. That code is finite,
so it ends anyway (`endsBelow`). The program itself never goes on from there, since such a close
never reaches it (`later_program`). -/
namespace Cringle.Tracked.Canceled

/-- What holds in each state after the cancellation. -/
structure After (s : State) : Prop where
  canceled : s.aborted.isSome
  distinct : Distinct (namesIn s.stack) s.fresh
  steady : Steady s

theorem after_step (i : Input) {s : State} (h : After s) : After (step i s) :=
  ⟨canceled_step i h.canceled, distinct_step h.distinct i, steady_step i h.steady⟩

/-- An outcome is on its way to this stack, and the program itself goes on with it. -/
structure Arrives (k : Stack) (s : State) : Prop where
  after : After s
  isOut : IsOut s
  later : Later EndsBelow k s.stack
  built : Built .program s.stack

/-- An outcome gets back to this stack. If the code `Looks`, that is not a value. -/
def Ends (k : Stack) (looks : Prop) : State → Prop :=
  GetsTo fun s => Arrives k s ∧ (looks → NoValue s)

/-- If this code starts after the cancellation, it ends, wherever the program itself runs it. -/
def EndsCanceled (p : Prog) : Prop :=
  ∀ s : State, After s → s.mode = .run p → Built .program s.stack → Ends s.stack (Looks p) s

theorem Ends.mono {k k' : Stack} {looks looks' : Prop} {s : State} (h : Ends k looks s)
    (below : Later EndsBelow k' k) (le : looks' → looks) : Ends k' looks' s :=
  GetsTo.mono h fun _ q =>
    ⟨⟨q.1.after, q.1.isOut, below.trans q.1.later, q.1.built⟩, fun l => q.2 (le l)⟩

/-- An outcome is there already. -/
theorem Ends.here {k : Stack} {looks : Prop} {s : State} (after : After s) (isOut : IsOut s)
    (stack : s.stack = k) (built : Built .program k) (noValue : looks → NoValue s) :
    Ends k looks s := by
  subst stack
  exact GetsTo.here ⟨⟨after, isOut, Later.refl _, built⟩, noValue⟩

/-- An exit is there already. -/
theorem Ends.leaves {k : Stack} {looks : Prop} {s : State} (after : After s) (leaves : Leaves s)
    (stack : s.stack = k) (built : Built .program k) : Ends k looks s :=
  Ends.here after ⟨_, leaves.choose_spec⟩ stack built fun _ => leaves.noValue

/-! ## Finite code above the program -/

/-- What finite code brought back to the program itself is on its way there. -/
theorem arrives {k : Stack} (built : Built .program k) {s : State} (after : After s)
    (isOut : IsOut s) (later : Later EndsBelow k s.stack) : Arrives k s := by
  obtain ⟨r, now, _⟩ := after.steady
  cases later_program later built now
  exact ⟨after, isOut, later, now⟩

/-- Finite code runs above a frame, and its outcome comes to that frame. What `After` says still
holds then. -/
theorem getsAbove {f : Frame} {k : Stack} {p : Prog} {s : State} (after : After s)
    (mode : s.mode = .run p) (stack : s.stack = f :: k) (finite : Finite p) :
    GetsTo (fun s => AtFrame f k s ∧ After s) s := by
  obtain ⟨r, built, _⟩ := after.steady
  have ends := (endsBelow finite _ (endClauses built none)).elim s after.distinct mode rfl
  refine GetsTo.keeping (fun i _ => after_step i) (ends.andThen fun s' back => ?_) after
  exact getsToFrame _ s' (stack ▸ back.later) back.isOut rfl back.distinct

/-- After finite code has run above a frame, the frame is the same, and the stack below it is still
in the program itself. -/
theorem belowFrame {f f' : Frame} {k k' : Stack} {s : State} (after : After s)
    (stack : s.stack = f' :: k') (later : Later EndsBelow k k') (built : Built .program k)
    (starts : Starts f) (first : LaterFrame EndsBelow (canAsk none k) f f') :
    f' = f ∧ Built .program k' := by
  have same : f' = f := by
    cases first with
    | same => rfl
    | owes => exact starts.elim
  subst same
  obtain ⟨r, now, _⟩ := after.steady
  rw [stack] at now
  cases now with
  | frame holds _ => cases f' <;> first | exact starts.elim | exact holds.elim
  | inside _ below => cases later_program later built below; exact ⟨rfl, below⟩

/-- **A cleanup ends, and then no value goes on.** The end of a block is a checkpoint. -/
theorem ends_tidy {looks : Prop} (id : Id) (kind : Kind) (owed : List Job) : FiniteJobs owed →
    ∀ (s : State) (out : Out) (errors : List (Nat × Err)), Built .program s.stack →
      s.aborted.isSome → After (s.tidy id kind owed out errors) →
      Ends s.stack looks (s.tidy id kind owed out errors) := by
  induction owed with
  | nil =>
    intro _ s out errors built canceled after
    exact Ends.leaves after (finish_leaves (s := s.emit _) canceled (free_of_program built) _ _)
      (State.same_finish _ _ _).stack built
  | cons job rest ih =>
    intro finite s out errors built canceled after
    have starts : Starts (.cleaning id kind rest out errors) :=
      fun j m => finite j (List.mem_cons_of_mem _ m)
    refine GetsTo.andThen (getsAbove (f := .cleaning id kind rest out errors) after rfl rfl
      (finite job (List.mem_cons_self ..))) fun s' ⟨there, after'⟩ => ?_
    obtain ⟨⟨o, mode⟩, _, f', k, stack, first, later⟩ := there
    obtain ⟨rfl, built'⟩ := belowFrame after' stack later built starts first
    refine .move fun i _ => ?_
    have next := after_step i after'
    rw [step_out i mode stack, hear_canceled after'.canceled] at next ⊢
    have tidies {s₁ : State} (same : s₁.stack = k) (canceled : s₁.aborted.isSome) (out : Out)
        (errors : List (Nat × Err)) (after : After (s₁.tidy id kind rest out errors)) :
        Ends s.stack looks (s₁.tidy id kind rest out errors) := by
      subst same
      exact (ih starts s₁ out errors built' canceled after).mono later fun l => l
    cases o with
    | thrown no e =>
      cases out with
      | value v =>
        exact tidies (State.stack_notice _ _)
          (by rw [State.aborted_notice]; exact after'.canceled) _ _ next
      | _ =>
        exact tidies (State.same_note _ _).stack
          (by rw [aborted_note]; exact after'.canceled) _ _ next
    | _ =>
      cases out <;>
        exact tidies (s₁ := { s' with stack := k }) rfl after'.canceled _ _ next

/-- **A clause ends, and then no value goes on.** Its end is a checkpoint too. -/
theorem ends_clause {looks : Prop} {id : Id} {k : Stack} {p : Prog} {s : State} (after : After s)
    (mode : s.mode = .run p) (stack : s.stack = .clause id :: k) (finite : Finite p)
    (built : Built .program k) : Ends k looks s := by
  refine GetsTo.andThen (getsAbove after mode stack finite) fun s' ⟨there, after'⟩ => ?_
  obtain ⟨⟨o, mode⟩, _, f', k', stack, first, later⟩ := there
  obtain ⟨rfl, built'⟩ := belowFrame (f := .clause id) after' stack later built trivial first
  refine .move fun i _ => ?_
  have next := after_step i after'
  have rule := step_out i mode stack
  rw [hear_canceled after'.canceled] at rule
  rw [rule] at next ⊢
  have free := free_of_program built'
  refine Ends.mono (Ends.leaves next ?_ ?_ built') later fun l => l
  · cases o with
    | leave x => exact ⟨x, rfl⟩
    | _ => exact look_leaves (s := State.emit { s' with stack := k' } _) after'.canceled free _
  · cases o with
    | leave x => rfl
    | _ => exact (State.same_look _ _).stack

/-! ## One frame of the program itself -/

/-- The code that this frame runs after a value or a caught error ends after the cancellation. The
proof needs nothing about the other frames here. -/
def FrameEnds : Frame → Prop
  | .next next => ∀ v, EndsCanceled (next v)
  | .tryCatch next => ∀ e, EndsCanceled (next e)
  | _ => True

/-- What this frame needs so that no value comes out of it if `looks` holds. In a `bind`, the
outcome that arrives is no value, or the next code `Looks`. In a `catch`, both have to be true. The
end of a block is a checkpoint, so `guard` needs nothing. -/
def StillLooks (looks : Prop) (s : State) : Frame → Prop
  | .next next => looks → NoValue s ∨ ∀ v, Looks (next v)
  | .tryCatch next => looks → NoValue s ∧ ∀ e, Looks (next e)
  | .guard .. => True
  | _ => looks → NoValue s

/-- **An outcome gets through one frame of the program itself.** -/
theorem ends_pass {looks : Prop} {f : Frame} {k : Stack} {s : State} (after : After s)
    (isOut : IsOut s) (stack : s.stack = f :: k) (built : Built .program (f :: k))
    (ends : FrameEnds f) (still : StillLooks looks s f) : Ends k looks s := by
  obtain ⟨o, mode⟩ := isOut
  obtain ⟨holds, below⟩ : Region.program.Holds f ∧ Built .program k := by
    cases built with | frame holds below => exact ⟨holds, below⟩
  have free := free_of_program below
  have noValue (h : NoValue s) : ∀ v, o ≠ .value v := by
    obtain ⟨o', mode', other⟩ := h
    cases mode.symm.trans mode'
    exact other
  refine .move fun i _ => ?_
  have next := after_step i after
  have rule := step_out i mode stack
  rw [hear_canceled after.canceled] at rule
  rw [rule] at next ⊢
  have over {s' : State} (after : After s') (same : s'.stack = k) (mode : s'.mode = .out o)
      (still : looks → NoValue s) : Ends k looks s' :=
    Ends.here after ⟨o, mode⟩ same below fun l => ⟨o, mode, noValue (still l)⟩
  cases f with
  | next more =>
    cases o with
    | value v =>
      exact (ends v _ next rfl below).mono (Later.refl _) fun l =>
        (still l).elim (fun no => absurd rfl (noValue no v)) fun all => all v
    | _ => exact Ends.here next ⟨_, rfl⟩ rfl below fun _ => ⟨_, rfl, fun _ => nofun⟩
  | tryCatch other =>
    cases o with
    | thrown no e =>
      exact (ends e _ next rfl below).mono (Later.refl _) fun l => (still l).2 e
    | _ => exact over next rfl rfl fun l => (still l).1
  | recover id selects other =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        by_cases same : to = some id
        · simp only [State.pass, same, ite_true] at next ⊢
          refine Ends.leaves next ?_ ?_ below
          · exact recovered_leaves (s := { s with stack := k }) after.canceled free _ _ _ _
          · exact stack_recovered (s := { s with stack := k }) after.canceled free _ _ _ _
        · simp only [State.pass, same, ite_false] at next ⊢
          exact over next rfl rfl still
      | _ => exact over next rfl rfl still
    | _ => exact over next rfl rfl still
  | guard id kind owed =>
    cases o with
    | thrown no e =>
      have same := State.stack_notice { s with stack := k } no
      refine Ends.mono (ends_tidy id kind owed holds _ _ _ ?_ ?_ next) ?_ fun l => l
      · show Built _ (State.notice _ no).stack
        rw [same]; exact below
      · show (State.notice _ no).aborted.isSome
        rw [State.aborted_notice]; exact after.canceled
      · show Later _ _ (State.notice _ no).stack
        rw [same]; exact Later.refl _
    | _ =>
      exact ends_tidy id kind owed holds (State.emit { s with stack := k } _) _ _ below
        after.canceled next
  | handle | callee | replacement => cases o <;> exact over next rfl rfl still
  | tryFinally => cases holds.1
  | inFinally | closer | closedCallee => cases holds
  | clause | cleaning => exact holds.elim

/-- Code of the program itself runs above a new frame. -/
theorem ends_above {looks : Prop} {f : Frame} {k : Stack} {p : Prog} {s : State}
    (code : EndsCanceled p) (after : After s) (mode : s.mode = .run p) (stack : s.stack = f :: k)
    (built : Built .program (f :: k)) (ends : FrameEnds f)
    (still : ∀ s, (Looks p → NoValue s) → StillLooks looks s f) : Ends k looks s := by
  have first := code s after mode (stack ▸ built)
  rw [stack] at first
  refine GetsTo.andThen first fun s' ⟨there, noValue⟩ => ?_
  have still := still s' noValue
  obtain ⟨after', isOut, later, built'⟩ := there
  generalize stack' : s'.stack = now at later built'
  cases later with
  | frame first below =>
    refine Ends.mono (ends_pass after' isOut stack' built' ?_ ?_) below fun l => l
    · cases first with
      | same => exact ends
      | owes => trivial
    · cases first with
      | same => exact still
      | owes => trivial
  | closer | closedCallee => cases built' with
    | frame holds _ => cases holds

/-! ## Every program -/

/-- A program ends after the cancellation if the rule for its first piece leads to an end. -/
theorem ofBeginCanceled {p : Prog}
    (h : ∀ (s : State) (breaks : Option Err), After s → Built .program s.stack →
      After (s.begin breaks p) → Ends s.stack (Looks p) (s.begin breaks p)) : EndsCanceled p := by
  intro s after mode built
  refine .move fun i _ => ?_
  have next := after_step i after
  have rule : step i s = s.begin i.breaks p := by
    unfold step; rw [mode]; dsimp only; rw [hear_canceled after.canceled]
  rw [rule] at next ⊢
  exact h s _ after built next

/-- **Each stoppable program ends** if it starts after the cancellation. -/
theorem endsCanceled {p : Prog} (stoppable : Stoppable p) : EndsCanceled p := by
  induction stoppable with
  | ret v =>
    exact ofBeginCanceled fun s _ _ built next =>
      Ends.here next ⟨_, rfl⟩ rfl built fun looks => nomatch looks
  | code n =>
    exact ofBeginCanceled fun s _ _ built next =>
      Ends.here next ⟨_, rfl⟩ rfl built fun looks => nomatch looks
  | raise e =>
    exact ofBeginCanceled fun s _ _ built next =>
      Ends.here next ⟨_, rfl⟩ rfl built fun _ => ⟨_, rfl, fun _ => nofun⟩
  | stop reason =>
    refine ofBeginCanceled fun s breaks _ built next => ?_
    refine Ends.here next (State.isOut_stop s reason) (State.same_stop s reason).stack built
      fun _ => ?_
    show NoValue (s.stop reason)
    unfold State.stop
    dsimp only
    split <;> exact ⟨_, rfl, fun _ => nofun⟩
  | host =>
    exact ofBeginCanceled fun s breaks after built next =>
      Ends.leaves next (start_leaves after.canceled (free_of_program built) _ _)
        (State.same_start s breaks none).stack built
  | ask key v =>
    refine ofBeginCanceled fun s breaks after built next => ?_
    have next : After (s.ask key v) := next
    show Ends _ _ (s.ask key v)
    unfold State.ask at next ⊢
    dsimp only at next ⊢
    split at next
    · exact Ends.leaves next ⟨_, rfl⟩ (State.same_report s _ _).stack built
    · rename_i id _ clause _ found
      obtain ⟨_, above, below, _, stack, _⟩ := seek_finds found
      have finite := built.handler (stack ▸ List.mem_append_right above (List.mem_cons_self ..))
      exact ends_clause next rfl rfl (finite v) built
    · exact Ends.leaves next (unanswered_leaves after.canceled (free_of_program built))
        (State.same_unanswered s).stack built
  | acquire _ =>
    refine ofBeginCanceled fun s breaks after built next => ?_
    have free := free_of_program built
    have next : After (s.reserve _) := next
    show Ends _ _ (s.reserve _)
    unfold State.reserve at next ⊢
    dsimp only at next ⊢
    split at next
    · exact Ends.leaves next ⟨_, rfl⟩ (State.same_report s _ _).stack built
    · exact Ends.leaves next (start_leaves after.canceled free _ _)
        (State.same_start s _ _).stack built
    · exact Ends.leaves next (unanswered_leaves after.canceled (free_of_program built))
        (State.same_unanswered s).stack built
  | @finalizer c finite =>
    refine ofBeginCanceled fun s breaks after built next => ?_
    have next : After (s.reserve (s.finalize c)) := next
    show Ends _ _ (s.reserve (s.finalize c))
    unfold State.reserve at next ⊢
    dsimp only at next ⊢
    split at next
    · exact Ends.leaves next ⟨_, rfl⟩ (State.same_report s _ _).stack built
    · rename_i found
      refine GetsTo.here ⟨arrives built next ⟨_, rfl⟩ ?_, fun looks => nomatch looks⟩
      refine laterOwned after.distinct (endClauses built none) (fun f wanted => ?_) found rfl
        (endsBelow finite)
      split at wanted
      · exact ⟨_, _, rfl⟩
      · cases wanted
    · exact Ends.leaves next (unanswered_leaves after.canceled (free_of_program built))
        (State.same_unanswered s).stack built
  | bind first next ih ihNext =>
    refine ofBeginCanceled fun s _ _ built after => ?_
    refine ends_above ih after rfl rfl (.frame (f := .next _) next built)
      ihNext fun s noValue looks => ?_
    cases looks with
    | first _ looks => exact .inl (noValue looks)
    | next _ looks => exact .inr looks
  | call body ih =>
    refine ofBeginCanceled fun s _ _ built after => ?_
    refine ends_above ih after rfl rfl (.frame (f := .callee s.fresh) trivial built)
      trivial fun s noValue looks => ?_
    cases looks with | call looks => exact noValue looks
  | handle key clause body ih =>
    refine ofBeginCanceled fun s _ _ built after => ?_
    refine ends_above ih after rfl rfl
      (.frame (f := .handle s.fresh key _) clause built) trivial fun s noValue looks => ?_
    cases looks with | handle _ _ looks => exact noValue looks
  | recover selects body next ih _ =>
    refine ofBeginCanceled fun s _ _ built after => ?_
    refine ends_above ih after rfl rfl
      (.frame (f := .recover s.fresh selects _) next built) trivial fun s noValue looks => ?_
    cases looks with | recover _ _ looks => exact noValue looks
  | tryCatch body next ih ihNext =>
    refine ofBeginCanceled fun s _ _ built after => ?_
    refine ends_above ih after rfl rfl (.frame (f := .tryCatch _) next built)
      ihNext fun s noValue looks => ?_
    cases looks with | tryCatch looks other => exact ⟨noValue looks, other⟩
  | @ensuring _ c body cleanup ih =>
    refine ofBeginCanceled fun s _ _ built after => ?_
    refine ends_above ih after rfl rfl
      (.frame (f := .guard s.fresh .ensuring [⟨none, c⟩]) (fun job m => ?_) built)
      trivial fun _ _ => trivial
    cases List.mem_singleton.mp m
    exact cleanup
  | «scoped» body ih =>
    refine ofBeginCanceled fun s _ _ built after => ?_
    exact ends_above ih after rfl rfl
      (.frame (f := .guard s.fresh .scope []) (fun _ m => nomatch m) built)
      trivial fun _ _ => trivial
  | @forever p body looks ih =>
    -- The round ends, and not with a value. So the frame of the loop starts no other round, and
    -- what such a round would do does not matter.
    refine ofBeginCanceled fun s _ _ built after => ?_
    have round := ih _ after rfl
      (.frame (f := .next fun _ => .forever p) (fun _ => body.forever looks) built)
    refine GetsTo.andThen round fun s' ⟨there, noValue⟩ => ?_
    obtain ⟨o, mode, other⟩ := noValue looks
    obtain ⟨after', _, later, built'⟩ := there
    generalize stack : s'.stack = now at later built'
    cases later with
    | frame first below =>
      cases first
      cases built' with
      | frame _ built' =>
        refine .move fun i _ => ?_
        have next := after_step i after'
        rw [step_out i mode stack] at next ⊢
        cases o with
        | value v => exact absurd rfl (other v)
        | _ =>
          exact Ends.mono (Ends.here next ⟨_, rfl⟩ rfl built' fun _ => ⟨_, rfl, fun _ => nofun⟩)
            below fun l => l
    | closer | closedCallee => cases built' with
      | frame holds _ => cases holds

/-! ## The whole stack -/

/-- The code in a frame of the program itself is stoppable, so it ends. -/
theorem frameEnds {f : Frame} (holds : Region.program.Holds f) : FrameEnds f := by
  cases f with
  | next | tryCatch => exact fun v => endsCanceled (holds v)
  | _ => trivial

/-- **After the cancellation, the run settles** once an outcome is on its way in the program itself.
A loop may wait on this stack, in a round that has met its last checkpoint. If that round returns a
value, one more round starts, and `endsCanceled` is about that one. -/
theorem settlesInProgram : ∀ {k : Stack} {s : State}, Arrives k s → GetsTo IsSettled s := by
  intro k
  induction k with
  | nil =>
    intro s ⟨after, ⟨o, mode⟩, later, built⟩
    generalize stack : s.stack = now at later built
    cases later with
    | nil =>
      refine .move fun i _ => .here ?_
      have heard := (State.stack_hear s i.cancel).trans stack
      unfold step
      rw [mode]
      dsimp only
      rw [heard]
      rfl
    | closer | closedCallee => cases built with
      | frame holds _ => cases holds
  | cons f k ih =>
    intro s ⟨after, isOut, later, built⟩
    generalize stack : s.stack = now at later built
    cases later with
    | @frame _ f' _ k' _ below =>
      have holds : Region.program.Holds f' := by cases built with | frame holds _ => exact holds
      have still : StillLooks False s f' := by cases f' <;> first | trivial | exact nofun
      refine GetsTo.andThen (ends_pass after isOut stack built (frameEnds holds) still) ?_
      intro s' ⟨there, _⟩
      exact ih ⟨there.after, there.isOut, below.trans there.later, there.built⟩
    | closer | closedCallee => cases built with
      | frame holds _ => cases holds

/-- All code that a frame holds inside a cleanup or a clause ends, and so do the jobs of the
cleanup itself. -/
theorem endsFrame_inside {f : Frame} {r : Region} {k : Stack} (built : Built r k)
    (code : Region.inside.Holds f ∨ Starts f) : EndsFrame (canAsk none k) f := by
  have clauses := endClauses built none
  cases f with
  | next | handle | recover | tryCatch =>
    exact fun v => endsBelow (code.elim (· v) False.elim) _ clauses
  | tryFinally => exact endsBelow (code.elim (·.2) False.elim) _ clauses
  | guard => exact fun job m => endsBelow (code.elim (· job m) False.elim) _ clauses
  | cleaning => exact fun job m => endsBelow (code.elim False.elim (· job m)) _ clauses
  | _ => trivial

/-- **After the cancellation, the run settles** once an outcome is on its way, wherever that is. -/
theorem settlesAnywhere {r : Region} {k : Stack} (built : Built r k) :
    ∀ {s : State}, After s → IsOut s → Later EndsBelow k s.stack → GetsTo IsSettled s := by
  have through {r : Region} {f : Frame} {k : Stack} (below : Built r k)
      (code : Region.inside.Holds f ∨ Starts f)
      (rest : ∀ {s : State}, After s → IsOut s → Later EndsBelow k s.stack → GetsTo IsSettled s)
      {s : State} (after : After s) (isOut : IsOut s) (later : Later EndsBelow (f :: k) s.stack) :
      GetsTo IsSettled s := by
    have frame := endsFrame_inside below code
    have back := getsBelow (fun f' first => passesOn (frame.later first)) _ s later isOut rfl
      after.distinct
    refine (GetsTo.keeping (fun i _ => after_step i) back after).andThen fun s' ⟨back, after⟩ => ?_
    exact rest after back.isOut back.later
  induction built with
  | nil => exact fun {_} after isOut later => settlesInProgram (arrives .nil after isOut later)
  | @frame r f k holds below ih =>
    cases r with
    | program =>
      exact fun {_} after isOut later =>
        settlesInProgram (arrives (.frame holds below) after isOut later)
    | inside => exact fun {_} => through below (.inl holds) ih
  | inside starts below ih => exact fun {_} => through below (.inr starts) ih

/-- **After a cancellation the run settles**, from any state that a stoppable program can be in. -/
theorem settlesAfter {s : State} (after : After s) : GetsTo IsSettled s := by
  obtain ⟨r, built, runs⟩ := after.steady
  -- One step is enough to get an outcome on its way.
  have soon (next : ∀ i : Input, i.reply ≠ .pending →
      IsOut (step i s) ∧ ∃ r, Built r (step i s).stack) : GetsTo IsSettled s :=
    .move fun i answers =>
      let ⟨isOut, _, built⟩ := next i answers
      settlesAnywhere built (after_step i after) isOut (Later.refl _)
  cases mode : s.mode with
  | settled => exact .here (by simp [IsSettled, mode])
  | out o => exact settlesAnywhere built after ⟨o, mode⟩ (Later.refl _)
  | ready p =>
    refine soon fun i _ => ⟨?_, (steady_step i after.steady).imp fun _ h => h.1⟩
    obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp after.canceled
    unfold step
    rw [mode]
    dsimp only
    rw [hear_canceled after.canceled, aborted]
    exact State.isOut_look _ _
  | wait id opens =>
    refine soon fun i answers => ⟨?_, (steady_step i after.steady).imp fun _ h => h.1⟩
    unfold step
    rw [mode]
    exact isOut_answer _ _ _ answers
  | run p =>
    rw [mode] at runs
    cases r with
    | program =>
      exact GetsTo.andThen (endsCanceled runs s after mode built) fun _ q => settlesInProgram q.1
    | inside =>
      have ends := (endsBelow runs _ (endClauses built none)).elim s after.distinct mode rfl
      refine (GetsTo.keeping (fun i _ => after_step i) ends after).andThen ?_
      intro s' ⟨back, after⟩
      exact settlesAnywhere built after back.isOut back.later

end Canceled

/-- **C1d.** If every step of the host ends and the caller cancels, the run of a stoppable
program settles. -/
theorem canceledEnds_always : C1d := by
  intro p stoppable world answers ⟨n, cancels⟩
  have before : run p ((List.range (n + 1)).map world) =
      step (world n) (run p ((List.range n).map world)) := by
    simp [run, List.range_succ]
  by_cases over : IsSettled (run p ((List.range n).map world))
  · exact ⟨n, over⟩
  have after : Canceled.After (run p ((List.range (n + 1)).map world)) := by
    refine ⟨?_, distinct_run p _, Canceled.steady_run stoppable _⟩
    rw [before, Canceled.aborted_step _ over]
    exact Canceled.hears cancels
  obtain ⟨m, there⟩ := (Canceled.settlesAfter after).reached (fun m => world (n + 1 + m))
    fun m => answers _
  refine ⟨n + 1 + m, ?_⟩
  have parts : run p ((List.range (n + 1 + m)).map world) =
      ((List.range m).map fun m => world (n + 1 + m)).foldl (fun s i => step i s)
        (run p ((List.range (n + 1)).map world)) := by
    simp only [run, List.range_add, List.map_append, List.foldl_append, List.map_map]
    rfl
  rw [parts]
  exact there

end Cringle.Tracked
