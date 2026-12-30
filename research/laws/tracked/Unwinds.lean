import Returns
/-! An outcome goes down through a stack, and the run settles, if the code in each frame ends.

`passesOn` is about one frame. The outcome gets to the frame below, although a cleanup, a `catch`
or the rest of the program may run first. `settles` is about a whole stack, in the middle of any
run. Nothing here needs a program without `forever`. It needs only that the code in the frames
ends below the clauses that it can ask. The proof of C1d uses `passesOn` too. -/
namespace Cringle.Tracked

/-- All code that this frame may still run ends. -/
def EndsFrame (clauses : List Clause) : Frame → Prop
  | .next next => ∀ v, EndsBelow clauses (next v)
  | .handle _ _ clause => ∀ v, EndsBelow clauses (clause v)
  | .recover _ _ next => ∀ s, EndsBelow clauses (next s)
  | .tryCatch next => ∀ e, EndsBelow clauses (next e)
  | .tryFinally _ cleanup _ => EndsBelow clauses cleanup
  | .guard _ _ owed | .cleaning _ _ owed _ _ => ∀ job ∈ owed, EndsBelow clauses job.run
  | _ => True

theorem EndsFrame.later {clauses : List Clause} {f f' : Frame} (h : EndsFrame clauses f)
    (later : LaterFrame EndsBelow clauses f f') : EndsFrame clauses f' := by
  cases later with
  | same => exact h
  | owes id kind owed more => exact fun job m => (List.mem_append.mp m).elim (more job) (h job)

/-- An outcome that comes to this frame gets to the frame below. -/
def PassesOn (clauses : List Clause) (f : Frame) : Prop :=
  ∀ (s : State) (o : Out) (k : Stack), Distinct (namesIn s.stack) s.fresh → s.mode = .out o →
    s.stack = f :: k → canAsk none k = clauses → GetsTo (Returns EndsBelow k) s

/-! ## Rules that end with an outcome -/

/-- An outcome is on its way. -/
def IsOut (s : State) : Prop := ∃ o, s.mode = .out o

namespace State

theorem stack_hear (s : State) (cancel : Option Err) : (s.hear cancel).stack = s.stack :=
  (same_hear s cancel).stack

theorem isOut_leave (s : State) (x : Exit) : IsOut (s.leave x) := ⟨_, rfl⟩

theorem isOut_look (s : State) (o : Out) : IsOut (s.look o) := by
  unfold look
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem isOut_endBlock (s : State) (o : Out) : IsOut (s.endBlock o) := by
  unfold endBlock
  split
  · exact isOut_leave _ _
  · exact isOut_leave _ _
  · exact isOut_look _ _

theorem isOut_finish (s : State) (o : Out) (errors : List (Nat × Err)) :
    IsOut (s.finish o errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact isOut_look _ _
    · exact isOut_endBlock _ _
  · exact isOut_endBlock s o

theorem isOut_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    IsOut (s.endFinally id out tail result) := by
  unfold endFinally
  cases result <;> cases tail <;> exact ⟨_, rfl⟩

theorem later_endFinally {E : Relation} {s : State} {k : Stack} (stack : s.stack = k) (id : Id)
    (out : Out) (tail : Tail) (result : Out) :
    Later E k (s.endFinally id out tail result).stack := by
  subst stack
  unfold endFinally
  cases result <;> cases tail <;> cases out <;>
    first | exact Later.refl _ | exact later_remember _ _

theorem getsThrough_inFinally {s : State} {k : Stack} (stack : s.stack = k) (id : Id) (out : Out)
    (tail : Tail) (o : Out) : IsOut (s.pass o (.inFinally id out tail)) ∧
      Later EndsBelow k (s.pass o (.inFinally id out tail)).stack := by
  have rule : s.pass o (.inFinally id out tail) = s.endFinally id out tail o := by cases o <;> rfl
  rw [rule]
  exact ⟨isOut_endFinally s id out tail o, later_endFinally stack id out tail o⟩

end State

/-! ## One frame -/

theorem step_out {s : State} {o : Out} {f : Frame} {k : Stack} (i : Input) (mode : s.mode = .out o)
    (stack : s.stack = f :: k) :
    step i s = ({ s.hear i.cancel with stack := k } : State).pass o f := by
  have heard : (s.hear i.cancel).stack = f :: k := (State.stack_hear s _).trans stack
  unfold step
  rw [mode]
  dsimp only
  rw [heard]

/-- One step is enough. -/
theorem GetsTo.inOne {k : Stack} {s : State} (distinct : Distinct (namesIn s.stack) s.fresh)
    (next : ∀ i, IsOut (step i s) ∧ Later EndsBelow k (step i s).stack) :
    GetsTo (Returns EndsBelow k) s :=
  .move fun i _ => .here ⟨(next i).1, (next i).2, distinct_step distinct i⟩

/-- An outcome comes to a stack that has changed since. It first goes through the frames that
say who closes the rest, one step for each, and there are only so many. -/
theorem getsBelow {f : Frame} {k : Stack}
    (passes : ∀ f', LaterFrame EndsBelow (canAsk none k) f f' → PassesOn (canAsk none k) f') :
    ∀ (now : Stack) (s : State), Later EndsBelow (f :: k) now → IsOut s → s.stack = now →
      Distinct (namesIn s.stack) s.fresh → GetsTo (Returns EndsBelow k) s := by
  intro now
  induction now with
  | nil => intro _ later; cases later
  | cons g now ih =>
    intro s later ⟨o, mode⟩ stack distinct
    have goesOn (below : Later EndsBelow (f :: k) now)
        (next : ∀ i, IsOut (step i s) ∧ (step i s).stack = now) :
        GetsTo (Returns EndsBelow k) s :=
      .move fun i _ => ih _ below (next i).1 (next i).2 (distinct_step distinct i)
    cases later with
    | frame first below =>
      refine (passes g first s o now distinct mode stack (canAsk_later below none)).mono ?_
      exact fun _ back => ⟨back.isOut, below.trans back.later, back.distinct⟩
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

/-- Code runs above a frame. It ends, and then the frame passes the outcome on. -/
theorem runsAbove {f : Frame} {k : Stack} {p : Prog} {s : State}
    (ends : EndsBelow (canAsk none (f :: k)) p)
    (passes : ∀ f', LaterFrame EndsBelow (canAsk none k) f f' → PassesOn (canAsk none k) f')
    (mode : s.mode = .run p) (stack : s.stack = f :: k)
    (distinct : Distinct (namesIn s.stack) s.fresh) : GetsTo (Returns EndsBelow k) s := by
  refine (ends.elim s distinct mode (by rw [stack])).andThen fun s' back => ?_
  exact getsBelow passes _ s' (stack ▸ back.later) back.isOut rfl back.distinct

/-- The library runs what a block still owes, one piece after the other. -/
theorem getsThrough_tidy {clauses : List Clause} (id : Id) (kind : Kind) (owed : List Job) :
    (∀ job ∈ owed, EndsBelow clauses job.run) → ∀ (s : State) (out : Out)
      (errors : List (Nat × Err)), canAsk none s.stack = clauses →
      Distinct (namesIn (s.tidy id kind owed out errors).stack)
        (s.tidy id kind owed out errors).fresh →
      GetsTo (Returns EndsBelow s.stack) (s.tidy id kind owed out errors) := by
  induction owed with
  | nil =>
    intro _ s out errors _ distinct
    refine .here ⟨State.isOut_finish _ _ _, ?_, distinct⟩
    have same := (State.same_finish (s.emit [.left id kind .finished]) out errors).stack
    show Later _ _ (State.finish _ _ _).stack
    rw [same]
    exact Later.refl _
  | cons job rest ih =>
    intro ends s out errors sees distinct
    refine runsAbove (f := .cleaning id kind rest out errors) (p := job.run)
      (by simpa [canAsk, sees] using ends job (List.mem_cons_self ..)) ?_ rfl rfl distinct
    intro f' later
    cases later
    intro s' o k distinct' mode stack sees'
    refine .move fun i _ => ?_
    have next := distinct_step distinct' i
    rw [step_out i mode stack] at next ⊢
    have tidies {s₁ : State} (same : s₁.stack = k) (out : Out) (errors : List (Nat × Err))
        (distinct : Distinct (namesIn (s₁.tidy id kind rest out errors).stack)
          (s₁.tidy id kind rest out errors).fresh) :
        GetsTo (Returns EndsBelow k) (s₁.tidy id kind rest out errors) := by
      subst same
      exact ih (fun job m => ends job (List.mem_cons_of_mem _ m)) s₁ out errors
        (sees'.trans sees) distinct
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact tidies (State.stack_notice _ _) _ _ next
      | _ => exact tidies (State.same_note _ _).stack _ _ next
    | _ => cases out <;> exact tidies rfl _ _ next

/-- A recovery runs its replacement, or something prevents that. -/
theorem getsThrough_recovered {clauses : List Clause} (id : Id) (reason : Stop) (pick : Pick)
    {next : Stop → Prog} (ends : ∀ s, EndsBelow clauses (next s)) {k : Stack} (s : State)
    (stack : s.stack = k) (sees : canAsk none k = clauses)
    (distinct : Distinct (namesIn (s.recovered id reason pick next).stack)
      (s.recovered id reason pick next).fresh) :
    GetsTo (Returns EndsBelow k) (s.recovered id reason pick next) := by
  subst stack
  unfold State.recovered at distinct ⊢
  dsimp only at distinct ⊢
  have isOver {s' : State} (isOut : IsOut s') (same : s'.stack = s.stack)
      (distinct : Distinct (namesIn s'.stack) s'.fresh) :
      GetsTo (Returns EndsBelow s.stack) s' :=
    .here ⟨isOut, same ▸ Later.refl _, distinct⟩
  split at distinct
  · exact isOver (State.isOut_endBlock _ _)
      ((State.same_throw (s.emit [.closed id]) _ _).trans (State.same_endBlock _ _)).stack distinct
  · exact isOver (State.isOut_leave _ _) (State.same_report (s.emit [.closed id]) _ _).stack
      distinct
  · exact isOver (State.isOut_look _ _) (State.same_look (s.emit [.closed id]) _).stack distinct
  · refine runsAbove (f := .replacement s.fresh) (p := next reason)
      (by simpa [canAsk, sees] using ends reason) ?_ rfl rfl distinct
    intro f' later
    cases later
    intro s' o k distinct' mode stack _
    refine .inOne distinct' fun i => ?_
    rw [step_out i mode stack]
    cases o <;> exact ⟨⟨_, rfl⟩, Later.refl _⟩

/-- **An outcome gets through each frame whose code ends.** -/
theorem passesOn {clauses : List Clause} {f : Frame} (ends : EndsFrame clauses f) :
    PassesOn clauses f := by
  intro s o k distinct mode stack sees
  -- The code that a frame leaves behind runs on the stack below.
  have runs {s' : State} {p : Prog} (ends : EndsBelow clauses p) (mode : s'.mode = .run p)
      (stack : s'.stack = k) (distinct : Distinct (namesIn s'.stack) s'.fresh) :
      GetsTo (Returns EndsBelow k) s' := by
    subst stack
    exact ends.elim s' distinct mode sees
  have over (next : ∀ i, IsOut (step i s) ∧ (step i s).stack = k) :
      GetsTo (Returns EndsBelow k) s :=
    .inOne distinct fun i => ⟨(next i).1, (next i).2 ▸ Later.refl _⟩
  have stepped := fun i => distinct_step distinct i
  have rule := fun i => step_out i mode stack
  cases f with
  | next next =>
    cases o with
    | value v =>
      refine .move fun i _ => ?_
      have d := stepped i
      rw [rule i] at d ⊢
      exact runs (ends v) rfl rfl d
    | _ => exact over fun i => by rw [rule i]; exact ⟨⟨_, rfl⟩, rfl⟩
  | tryCatch next =>
    cases o with
    | thrown no e =>
      refine .move fun i _ => ?_
      have d := stepped i
      rw [rule i] at d ⊢
      exact runs (ends e) rfl rfl d
    | _ => exact over fun i => by rw [rule i]; exact ⟨⟨_, rfl⟩, rfl⟩
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        refine .move fun i _ => ?_
        have d := stepped i
        rw [rule i] at d ⊢
        by_cases same : to = some id
        · simp only [State.pass, same, ite_true] at d ⊢
          exact getsThrough_recovered id reason _ ends _ rfl sees d
        · simp only [State.pass, same, ite_false] at d ⊢
          exact .here ⟨⟨_, rfl⟩, Later.refl _, d⟩
      | _ => exact over fun i => by rw [rule i]; exact ⟨⟨_, rfl⟩, rfl⟩
    | _ => exact over fun i => by rw [rule i]; exact ⟨⟨_, rfl⟩, rfl⟩
  | clause id =>
    cases o with
    | leave x => exact over fun i => by rw [rule i]; exact ⟨⟨_, rfl⟩, rfl⟩
    | _ =>
      refine over fun i => ?_
      rw [rule i]
      exact ⟨State.isOut_look _ _, (State.same_look _ _).stack⟩
  | tryFinally id cleanup tail =>
    refine .move fun i _ => ?_
    have d := stepped i
    rw [rule i] at d ⊢
    refine runsAbove (f := .inFinally id o tail) (p := cleanup)
      (by show EndsBelow (canAsk none k) cleanup; rw [sees]; exact ends) ?_ (by cases o <;> rfl)
      (by cases o <;> rfl) d
    intro f' later
    cases later
    intro s' o' k' distinct' mode' stack' _
    refine .inOne distinct' fun i => ?_
    rw [step_out i mode' stack']
    exact State.getsThrough_inFinally rfl id o tail o'
  | inFinally id out tail =>
    refine .inOne distinct fun i => ?_
    rw [rule i]
    exact State.getsThrough_inFinally rfl id out tail o
  | closer x =>
    refine over fun i => ?_
    rw [rule i]
    cases o with
    | thrown no e => exact ⟨State.isOut_leave _ _, (State.same_note _ _).stack⟩
    | _ => exact ⟨State.isOut_leave _ _, rfl⟩
  | guard id kind owed =>
    refine .move fun i _ => ?_
    have d := stepped i
    rw [rule i] at d ⊢
    have tidies {s₁ : State} (same : s₁.stack = k)
        (distinct : Distinct (namesIn (s₁.tidy id kind owed o []).stack)
          (s₁.tidy id kind owed o []).fresh) :
        GetsTo (Returns EndsBelow k) (s₁.tidy id kind owed o []) := by
      subst same
      exact getsThrough_tidy id kind owed ends s₁ o [] sees distinct
    cases o with
    | thrown no e => exact tidies (State.stack_notice _ _) d
    | _ => exact tidies rfl d
  | cleaning id kind owed out errors =>
    refine .move fun i _ => ?_
    have d := stepped i
    rw [rule i] at d ⊢
    have tidies {s₁ : State} (same : s₁.stack = k) (out : Out) (errors : List (Nat × Err))
        (distinct : Distinct (namesIn (s₁.tidy id kind owed out errors).stack)
          (s₁.tidy id kind owed out errors).fresh) :
        GetsTo (Returns EndsBelow k) (s₁.tidy id kind owed out errors) := by
      subst same
      exact getsThrough_tidy id kind owed ends s₁ out errors sees distinct
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact tidies (State.stack_notice _ _) _ _ d
      | _ => exact tidies (State.same_note _ _).stack _ _ d
    | _ => cases out <;> exact tidies rfl _ _ d
  | _ => exact over fun i => by rw [rule i]; cases o <;> exact ⟨⟨_, rfl⟩, rfl⟩

/-! ## The whole stack -/

/-- All code that this stack may still run ends. -/
def EndsStack : Stack → Prop
  | [] => True
  | f :: k => EndsFrame (canAsk none k) f ∧ EndsStack k

theorem EndsStack.later {k k' : Stack} (later : Later EndsBelow k k') (h : EndsStack k) :
    EndsStack k' := by
  induction later with
  | nil => exact h
  | frame first below ih =>
    exact ⟨by rw [canAsk_later below]; exact h.1.later first, ih h.2⟩
  | closer x _ ih | closedCallee x _ ih => exact ⟨trivial, ih h⟩

def IsSettled (s : State) : Prop := (s.mode matches .settled) = true

/-- **The run settles** if an outcome comes to a stack whose code ends. -/
theorem settles : ∀ {k : Stack} {s : State}, EndsStack k → Later EndsBelow k s.stack → IsOut s →
    Distinct (namesIn s.stack) s.fresh → GetsTo IsSettled s := by
  intro k
  induction k with
  | nil =>
    intro s _ later isOut distinct
    generalize stack : s.stack = now at later
    induction now generalizing s with
    | nil =>
      obtain ⟨o, mode⟩ := isOut
      refine .move fun i _ => .here ?_
      have heard := (State.stack_hear s i.cancel).trans stack
      unfold step
      rw [mode]
      dsimp only
      rw [heard]
      rfl
    | cons g now ih =>
      obtain ⟨o, mode⟩ := isOut
      have goesOn (below : Later EndsBelow [] now)
          (next : ∀ i, IsOut (step i s) ∧ (step i s).stack = now) : GetsTo IsSettled s :=
        .move fun i _ => ih (next i).1 (distinct_step distinct i) (next i).2 below
      cases later with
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
  | cons f k ih =>
    intro s ends later isOut distinct
    refine (getsBelow (fun f' first => passesOn (ends.1.later first)) _ s later isOut rfl
      distinct).andThen fun s' back => ?_
    exact ih ends.2 back.later back.isOut back.distinct

end Cringle.Tracked
