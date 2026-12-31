import Unwinds
import Ending
/-! **C1e.** A finite program ends if its steps do. The proof goes by induction on what `Finite`
says about the program (`endsBelow`). Each part of it ends below any clauses that end. A handler
adds its own clause to them. That clause is a part of the same program, so by then it is known to
end below the older clauses, and these are the only ones that it can ask.

`settlesInTheMiddle` says the same about any state in the middle of a run, if the code that runs
and the code in every frame are finite. -/
namespace Cringle.Tracked

namespace State

theorem mode_hear (s : State) (cancel : Option Err) : (s.hear cancel).mode = s.mode := by
  unfold hear; split <;> rfl

theorem isOut_stop (s : State) (reason : Stop) : IsOut (s.stop reason) := by
  unfold stop
  dsimp only
  split <;> exact ⟨_, rfl⟩

end State

/-- These clauses end, each below the ones after it. -/
def EndClauses : List Clause → Prop
  | [] => True
  | clause :: more => (∀ v, EndsBelow more (clause v)) ∧ EndClauses more

theorem EndClauses.further {nearer more : List Clause} (h : EndClauses (nearer ++ more)) :
    EndClauses more := by
  induction nearer with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

/-- The rule has already produced an outcome, and it left the stack alone. -/
theorem getsOut {k : Stack} {s s' : State} (isOut : IsOut s') (same : SameStack s s')
    (stack : s.stack = k) (distinct : Distinct (namesIn s'.stack) s'.fresh) :
    GetsTo (Returns EndsBelow k) s' :=
  .here ⟨isOut, (same.stack.trans stack) ▸ Later.refl _, distinct⟩

/-- A program ends if the rule for its first piece leads to an end. -/
theorem ofBegin {clauses : List Clause} {p : Prog}
    (h : ∀ (s : State) (breaks : Option Err), Distinct (namesIn s.stack) s.fresh →
      s.mode = .run p → canAsk none s.stack = clauses →
      Distinct (namesIn (s.begin breaks p).stack) (s.begin breaks p).fresh →
      GetsTo (Returns EndsBelow s.stack) (s.begin breaks p)) : EndsBelow clauses p := by
  refine .intro fun s distinct mode sees => .move fun i _ => ?_
  have next := distinct_step distinct i
  have rule : step i s = (s.hear i.cancel).begin i.breaks p := by unfold step; rw [mode]
  have heard := State.same_hear s i.cancel
  rw [rule] at next ⊢
  rw [← heard.stack] at sees ⊢
  exact h _ _ (heard.numbered distinct) ((State.mode_hear s _).trans mode) sees next

/-- A piece of the program runs above a new frame. -/
theorem opens (f : Frame) {k : Stack} {p : Prog} {s : State}
    (ends : EndsBelow (canAsk none (f :: k)) p) (frame : EndsFrame (canAsk none k) f)
    (mode : s.mode = .run p) (stack : s.stack = f :: k)
    (distinct : Distinct (namesIn s.stack) s.fresh) : GetsTo (Returns EndsBelow k) s :=
  runsAbove ends (fun _ later => passesOn (frame.later later)) mode stack distinct

/-- A step of the host ends, and an open gives its release to the scope. -/
theorem getsThrough_start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    {by_ : By}
    (owns : ∀ scope release, opens = some (scope, release) → ∀ step v,
      Later EndsBelow s.stack (State.own scope ⟨step, release v⟩ s.stack))
    (distinct : Distinct (namesIn (s.start breaks opens by_).stack)
      (s.start breaks opens by_).fresh) :
    GetsTo (Returns EndsBelow s.stack) (s.start breaks opens by_) := by
  have same := State.same_start s breaks opens (by_ := by_)
  by_cases isOut : IsOut (s.start breaks opens by_)
  · exact getsOut isOut same rfl distinct
  have waits : (s.start breaks opens by_).mode = .wait s.fresh opens := by
    unfold State.start at isOut ⊢
    split at isOut
    · exact absurd (State.isOut_leave _ _) isOut
    · exact absurd (State.isOut_look _ _) isOut
    · exact absurd (State.isOut_leave _ _) isOut
    · simp_all [State.emit]
  refine .move fun i answers => .here ?_
  have next := distinct_step distinct i
  have heard := (State.stack_hear (s.start breaks opens by_) i.cancel).trans same.stack
  have rule : step i (s.start breaks opens by_) =
      ((s.start breaks opens by_).hear i.cancel).answer s.fresh opens i.reply := by
    unfold step; rw [waits]
  rw [rule] at next ⊢
  generalize (s.start breaks opens by_).hear i.cancel = s₁ at heard next ⊢
  suffices IsOut (s₁.answer s.fresh opens i.reply) ∧
      Later EndsBelow s.stack (s₁.answer s.fresh opens i.reply).stack from
    ⟨this.1, this.2, next⟩
  cases reply : i.reply with
  | pending => exact absurd reply answers
  | ok v =>
    cases opens with
    | none =>
      exact ⟨State.isOut_look _ _, by
        rw [State.answer, (State.same_look _ _).stack]; exact heard ▸ Later.refl _⟩
    | some pair =>
      refine ⟨State.isOut_look _ _, ?_⟩
      rw [State.answer, (State.same_look _ _).stack]
      show Later _ _ (State.own pair.1 _ s₁.stack)
      rw [heard]
      exact owns _ _ rfl _ v
  | fail e =>
    unfold State.answer
    dsimp only
    split
    · split
      · exact ⟨State.isOut_look _ _, by
          rw [(State.same_look _ _).stack]; exact heard ▸ Later.refl _⟩
      · exact ⟨State.isOut_look _ _, by
          rw [(State.same_look _ _).stack]; exact heard ▸ Later.refl _⟩
    · exact ⟨⟨_, rfl⟩, heard ▸ Later.refl _⟩

/-- A request without an answer ends the program, or it throws in cleanup. -/
theorem getsThrough_unanswered (s : State)
    (distinct : Distinct (namesIn s.unanswered.stack) s.unanswered.fresh) :
    GetsTo (Returns EndsBelow s.stack) s.unanswered := by
  cases free : isFree s.stack with
  | true =>
    rw [State.unanswered_free free] at distinct ⊢
    exact getsThrough_start s _ none (by simp) distinct
  | false =>
    rw [State.unanswered_inside free] at distinct ⊢
    exact getsOut ⟨_, rfl⟩ (State.same_throw s _ _) rfl distinct

/-- The nearest scope takes over what ends below the clauses that it can ask. -/
theorem laterOwned {s : State} (distinct : Distinct (namesIn s.stack) s.fresh)
    (ends : EndClauses (canAsk none s.stack)) {scope : Id} {f : Frame} {isCleanup : Bool}
    {owns : Frame → Bool} (only : ∀ f, owns f = true → ∃ id owed, f = .guard id .scope owed)
    (found : seek owns false none s.stack = .found f isCleanup) (isScope : f.name = some scope)
    {job : Job} (cleanup : ∀ clauses, EndClauses clauses → EndsBelow clauses job.run) :
    Later EndsBelow s.stack (State.own scope job s.stack) := by
  obtain ⟨wanted, above, below, nearer, stack, sees⟩ := seek_finds found
  obtain ⟨id, owed, rfl⟩ := only f wanted
  cases isScope
  have once := distinct.once
  rw [sees] at ends
  rw [stack] at once ⊢
  exact later_own once (cleanup _ ends.further)

/-- A request to the nearest scope. `next` goes on with that scope. -/
theorem getsThrough_reserve (s : State) {next : Id → State}
    (before : Distinct (namesIn s.stack) s.fresh) (ends : EndClauses (canAsk none s.stack))
    (goesOn : ∀ scope,
      (∀ job : Job, (∀ clauses, EndClauses clauses → EndsBelow clauses job.run) →
        Later EndsBelow s.stack (State.own scope job s.stack)) →
      Distinct (namesIn (next scope).stack) (next scope).fresh →
      GetsTo (Returns EndsBelow s.stack) (next scope))
    (distinct : Distinct (namesIn (s.reserve next).stack) (s.reserve next).fresh) :
    GetsTo (Returns EndsBelow s.stack) (s.reserve next) := by
  unfold State.reserve at distinct ⊢
  dsimp only at distinct ⊢
  split at distinct
  · exact getsOut (State.isOut_leave _ _) (State.same_report s _ _) rfl distinct
  · rename_i found
    refine goesOn _ (fun job cleanup => laterOwned before ends (fun f wanted => ?_) found rfl
      cleanup) distinct
    split at wanted
    · exact ⟨_, _, rfl⟩
    · cases wanted
  · exact getsThrough_unanswered s distinct

/-- A clause runs above the program that asked. It ends below the clauses under its own. -/
theorem getsThrough_ask (s : State) (key : Nat) (v : Val)
    (before : Distinct (namesIn s.stack) s.fresh) (ends : EndClauses (canAsk none s.stack))
    (distinct : Distinct (namesIn (s.ask key v).stack) (s.ask key v).fresh) :
    GetsTo (Returns EndsBelow s.stack) (s.ask key v) := by
  unfold State.ask at distinct ⊢
  dsimp only at distinct ⊢
  split at distinct
  · exact getsOut (State.isOut_leave _ _) (State.same_report s _ _) rfl distinct
  · rename_i id key' clause isCleanup found
    obtain ⟨_, above, below, nearer, stack, sees⟩ := seek_finds found
    have once := before.once
    rw [sees] at ends
    rw [stack] at once
    refine opens (.clause id) ?_ trivial rfl rfl distinct
    show EndsBelow (canAsk (some id) s.stack) _
    rw [stack, canAsk_clause once]
    exact ends.further.1 v
  · exact getsThrough_unanswered s distinct

/-- **Each finite program ends** below any clauses that end. -/
theorem endsBelow {p : Prog} (finite : Finite p) :
    ∀ clauses, EndClauses clauses → EndsBelow clauses p := by
  induction finite with
  | ret v =>
    exact fun clauses _ => ofBegin fun s breaks _ _ _ d =>
      getsOut ⟨_, rfl⟩ ⟨rfl, Nat.le_refl _⟩ rfl d
  | code n =>
    exact fun clauses _ => ofBegin fun s breaks _ _ _ d =>
      getsOut ⟨_, rfl⟩ ⟨rfl, Nat.le_refl _⟩ rfl d
  | raise e =>
    exact fun clauses _ => ofBegin fun s breaks _ _ _ d =>
      getsOut ⟨_, rfl⟩ (State.same_throw s _ _) rfl d
  | stop reason =>
    exact fun clauses _ => ofBegin fun s breaks _ _ _ d =>
      getsOut (State.isOut_stop s reason) (State.same_stop s reason) rfl d
  | host =>
    exact fun clauses _ => ofBegin fun s breaks _ _ _ d =>
      getsThrough_start s breaks none (by simp) d
  | ask key v =>
    exact fun clauses ends => ofBegin fun s breaks before mode sees d =>
      getsThrough_ask s key v before (sees ▸ ends) d
  | acquire _ ih =>
    refine fun clauses ends => ofBegin fun s breaks before mode sees d => ?_
    exact getsThrough_reserve s before (sees ▸ ends) (fun scope found d' =>
      getsThrough_start s breaks _ (fun scope' release same step v => by
        cases same
        exact found ⟨step, _⟩ (ih v)) d') d
  | finalizer _ ih =>
    refine fun clauses ends => ofBegin fun s breaks before mode sees d => ?_
    exact getsThrough_reserve s before (sees ▸ ends) (fun scope found d' =>
      .here ⟨⟨_, rfl⟩, found ⟨s.fresh, _⟩ ih, d'⟩) d
  | bind _ _ first next =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    exact opens (.next _) (first _ (by simpa [canAsk, sees] using ends))
      (fun v => next v _ (sees ▸ ends)) rfl rfl d
  | call _ ih =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    exact opens (.callee s.fresh) (ih _ (by simpa [canAsk, sees] using ends)) trivial rfl rfl d
  | handle key _ _ clause body =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    have clauseEnds := fun v => clause v _ (sees ▸ ends)
    exact opens (.handle s.fresh key _) (body _ ⟨clauseEnds, sees ▸ ends⟩) clauseEnds rfl rfl d
  | recover selects _ _ body next =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    exact opens (.recover s.fresh selects _) (body _ (by simpa [canAsk, sees] using ends))
      (fun reason => next reason _ (sees ▸ ends)) rfl rfl d
  | tryCatch _ _ body next =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    exact opens (.tryCatch _) (body _ (by simpa [canAsk, sees] using ends))
      (fun e => next e _ (sees ▸ ends)) rfl rfl d
  | tryFinally tail _ _ body cleanup =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    exact opens (.tryFinally s.fresh _ tail) (body _ (by simpa [canAsk, sees] using ends))
      (cleanup _ (sees ▸ ends)) rfl rfl d
  | ensuring _ _ body cleanup =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    exact opens (.guard s.fresh .ensuring [⟨none, _⟩])
      (body _ (by simpa [canAsk, sees] using ends))
      (fun job m => by cases List.mem_singleton.mp m; exact cleanup _ (sees ▸ ends)) rfl rfl d
  | «scoped» _ ih =>
    refine fun clauses ends => ofBegin fun s breaks _ _ sees d => ?_
    exact opens (.guard s.fresh .scope []) (ih _ (by simpa [canAsk, sees] using ends))
      (fun job m => by cases m) rfl rfl d

/-! ## A state in the middle of a run -/

/-- A frame whose code is finite. -/
def FiniteFrame : Frame → Prop
  | .next next => ∀ v, Finite (next v)
  | .handle _ _ clause => ∀ v, Finite (clause v)
  | .recover _ _ next => ∀ s, Finite (next s)
  | .tryCatch next => ∀ e, Finite (next e)
  | .tryFinally _ cleanup _ => Finite cleanup
  | .guard _ _ owed | .cleaning _ _ owed _ _ => ∀ job ∈ owed, Finite job.run
  | _ => True

theorem endClauses_of_finite {k : Stack} (finite : ∀ f ∈ k, FiniteFrame f) :
    ∀ hidden, EndClauses (canAsk hidden k) := by
  induction k with
  | nil => exact fun hidden => by cases hidden <;> trivial
  | cons f k ih =>
    have ih := ih fun f m => finite f (List.mem_cons_of_mem _ m)
    have first := finite f (List.mem_cons_self ..)
    intro hidden
    cases f with
    | handle id key clause =>
      cases hidden with
      | none => exact ⟨fun v => endsBelow (first v) _ (ih none), ih none⟩
      | some _ => exact ih _
    | _ => cases hidden <;> exact ih _

theorem endsStack_of_finite {k : Stack} (finite : ∀ f ∈ k, FiniteFrame f) : EndsStack k := by
  induction k with
  | nil => trivial
  | cons f k ih =>
    have rest := fun f m => finite f (List.mem_cons_of_mem _ m)
    have first := finite f (List.mem_cons_self ..)
    have ends := endClauses_of_finite rest none
    refine ⟨?_, ih rest⟩
    cases f with
    | next | handle | recover | tryCatch => exact fun v => endsBelow (first v) _ ends
    | tryFinally => exact endsBelow first _ ends
    | guard | cleaning => exact fun job m => endsBelow (first job m) _ ends
    | _ => trivial

/-- **A finite program that runs on a stack of finite code settles**, if the numbers of the open
blocks are `Distinct`. They are in every run (`distinct_run`). -/
theorem settlesInTheMiddle {p : Prog} {s : State} (mode : s.mode = .run p) (finite : Finite p)
    (below : ∀ f ∈ s.stack, FiniteFrame f) (distinct : Distinct (namesIn s.stack) s.fresh) :
    GetsTo IsSettled s :=
  ((endsBelow finite _ (endClauses_of_finite below none)).elim s distinct mode rfl).andThen
    fun _ back => settles (endsStack_of_finite below) back.later back.isOut back.distinct

/-- **C1e.** If every step of the host ends, the run of a finite program settles. -/
theorem finiteEnds_always : C1e := by
  intro p finite world answers
  refine GetsTo.reached (Q := IsSettled) (s := start p) (.move fun i _ => ?_) world answers
  have distinct : Distinct (namesIn (step i (start p)).stack) (step i (start p)).fresh :=
    distinct_step (s := start p) ⟨List.nodup_nil, by simp [start, namesIn]⟩ i
  cases cancel : i.cancel with
  | none =>
    have first : step i (start p) = { start p with mode := .run p }.emit [.start] := by
      simp [step, start, State.hear, cancel]
    rw [first] at distinct ⊢
    exact settlesInTheMiddle rfl finite (fun f m => by cases m) distinct
  | some reason =>
    have first : step i (start p) = ((start p).hear i.cancel).look (.value 0) := by
      simp [step, start, State.hear, State.emit, cancel]
    rw [first] at distinct ⊢
    refine settles (k := []) trivial ?_ (State.isOut_look _ _) distinct
    rw [(State.same_look _ _).stack, State.stack_hear]
    exact .nil

end Cringle.Tracked
