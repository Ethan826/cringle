import OpenCode
/-! No two open blocks have the same number, in any run.

A block that opens takes the next number, and every other rule keeps the blocks of the stack or
takes some off. So this needs nothing about the reader. -/
namespace Cringle.Tracked

/-- The blocks of `s'` are among these, and no number was taken back. -/
structure Within (names : List Id) (s s' : State) : Prop where
  names : (namesIn s'.stack).Sublist names
  fresh : s.fresh ≤ s'.fresh

/-- The stack is the same, and no number was taken back. -/
structure SameStack (s s' : State) : Prop where
  stack : s'.stack = s.stack
  fresh : s.fresh ≤ s'.fresh

/-- Whatever a rule does with these blocks open, the open blocks keep different numbers. -/
def Numbered (names : List Id) (s s' : State) : Prop :=
  Distinct names s.fresh → Distinct (namesIn s'.stack) s'.fresh

theorem SameStack.trans {a b c : State} (h : SameStack a b) (h' : SameStack b c) :
    SameStack a c := ⟨h'.stack.trans h.stack, Nat.le_trans h.fresh h'.fresh⟩

theorem Within.numbered {names : List Id} {s s' : State} (h : Within names s s') :
    Numbered names s s' := fun distinct => distinct.mono h.names h.fresh

theorem SameStack.within {s s' : State} (h : SameStack s s') : Within (namesIn s.stack) s s' :=
  ⟨by rw [h.stack]; exact List.Sublist.refl _, h.fresh⟩

theorem SameStack.numbered {s s' : State} (h : SameStack s s') :
    Numbered (namesIn s.stack) s s' := h.within.numbered

namespace State

theorem same_notice (s : State) (no : Nat) : SameStack s (s.notice no) :=
  ⟨stack_notice s no, Nat.le_of_eq (fresh_notice s no).symm⟩

theorem same_note (s : State) (es : List (Nat × Err)) : SameStack s (s.note es) := by
  suffices ∀ s : State, SameStack s (es.foldl (fun s e => s.notice e.1) s) from
    ⟨(this s).stack, (this s).fresh⟩
  induction es with
  | nil => exact fun s => ⟨rfl, Nat.le_refl _⟩
  | cons e es ih => exact fun s => (same_notice s e.1).trans (ih _)

theorem same_throw (s : State) (e : Err) (by_ : By) : SameStack s (s.throw e by_) :=
  ⟨rfl, Nat.le_succ _⟩

theorem same_leave (s : State) (x : Exit) : SameStack s (s.leave x) := ⟨rfl, Nat.le_refl _⟩

theorem same_report (s : State) (x : Exit) (e : Err) :
    SameStack s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) := by
  refine SameStack.trans (b := { s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library])
    ⟨rfl, Nat.le_succ _⟩ ((same_note _ [(s.fresh, e)]).trans (same_leave _ x))

theorem same_look (s : State) (o : Out) : SameStack s (s.look o) := by
  unfold look; split <;> exact ⟨rfl, Nat.le_refl _⟩

theorem same_endBlock (s : State) (out : Out) : SameStack s (s.endBlock out) := by
  unfold endBlock
  split
  · exact same_report s _ _
  · exact (same_note s _).trans (same_report _ _ _)
  · exact same_look s _

theorem same_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    SameStack s (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (same_note s _).trans (same_look _ _)
    · exact (same_throw s _ _).trans (same_endBlock _ _)
  · exact same_endBlock s _

theorem numbered_enter (s : State) (kind : Kind) (frame : Id → Frame) (body : Prog)
    (name : (frame s.fresh).name = some s.fresh) :
    Numbered (namesIn s.stack) s (s.enter kind frame body) := by
  intro distinct
  show Distinct (namesIn (frame s.fresh :: s.stack)) (s.fresh + 1)
  rw [namesIn_cons, name]
  exact distinct.enter

/-- A block that tidies up is open until its last piece of cleanup is over. -/
theorem within_tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) :
    Within (id :: namesIn s.stack) s (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    have same := same_finish (s.emit [.left id kind .finished]) out errors
    exact ⟨by rw [same.stack]; exact List.sublist_cons_self _ _, same.fresh⟩
  | cons job rest => exact ⟨List.Sublist.refl _, Nat.le_refl _⟩

theorem Within.after {names : List Id} {a b c : State} (h : SameStack a b) (h' : Within names b c) :
    Within names a c := ⟨h'.names, Nat.le_trans h.fresh h'.fresh⟩

theorem same_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    Within (namesIn s.stack) s (s.endFinally id out tail result) := by
  unfold endFinally
  cases result <;> cases tail <;> cases out <;>
    exact ⟨by simp [go, emit, namesIn_remember], Nat.le_refl _⟩

theorem numbered_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) :
    Numbered (namesIn s.stack) s (s.recovered id reason pick next) := by
  unfold recovered
  dsimp only
  split
  · exact ((same_throw (s.emit [.closed id]) _ _).trans (same_endBlock _ _)).numbered
  · exact (same_report (s.emit [.closed id]) _ _).numbered
  · exact (same_look (s.emit [.closed id]) _).numbered
  · exact numbered_enter (s.emit [.closed id]) _ _ _ rfl

/-- An outcome goes through one frame. -/
theorem numbered_pass (s : State) (o : Out) (f : Frame) :
    Numbered (namesIn (f :: s.stack)) s (s.pass o f) := by
  have off {s' : State} (h : Numbered (namesIn s.stack) s s') :
      Numbered (namesIn (f :: s.stack)) s s' := fun distinct =>
    h (distinct.mono (by rw [namesIn_cons]; exact List.sublist_append_right _ _) (Nat.le_refl _))
  have same {s' : State} (stack : s'.stack = s.stack) (fresh : s'.fresh = s.fresh) :
      Numbered (namesIn (f :: s.stack)) s s' :=
    off (SameStack.numbered ⟨stack, Nat.le_of_eq fresh.symm⟩)
  have tidies {id : Id} (name : f.name = some id) {b : State} (h : SameStack s b) (kind : Kind)
      (owed : List Job) (out : Out) (errors : List (Nat × Err)) :
      Numbered (namesIn (f :: s.stack)) s (b.tidy id kind owed out errors) := by
    have within := Within.after h (within_tidy b id kind owed out errors)
    rw [h.stack] at within
    rw [namesIn_cons, name]
    exact within.numbered
  cases f with
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Numbered _ s (if to = some id then _ else _)
        split
        · exact off (numbered_recovered s id reason _ next)
        · exact same rfl rfl
      | _ => exact same rfl rfl
    | _ => exact same rfl rfl
  | clause id =>
    cases o with
    | leave x => exact same rfl rfl
    | _ => exact off (same_look (s.emit [.answered id _]) _).numbered
  | tryFinally id cleanup tail =>
    exact Within.numbered ⟨List.Sublist.refl _, Nat.le_refl _⟩
  | inFinally id out tail => exact off (same_endFinally s id out tail o).numbered
  | closer x => cases o <;> first | exact same rfl rfl | exact off (same_note s _).numbered
  | guard id kind owed =>
    cases o with
    | thrown no e =>
      have noticed := same_notice s no
      exact tidies (b := (s.notice no).emit [.clean id kind _]) rfl
        ⟨noticed.stack, noticed.fresh⟩ _ _ _ _
    | _ => exact tidies (b := s.emit [.clean id kind _]) rfl ⟨rfl, Nat.le_refl _⟩ _ _ _ _
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact tidies rfl (same_notice s no) _ _ _ _
      | _ => exact tidies rfl (same_note s _) _ _ _ _
    | _ => cases out <;> exact tidies rfl ⟨rfl, Nat.le_refl _⟩ _ _ _ _
  | _ => cases o <;> exact same rfl rfl

/-! ## Code runs -/

theorem same_start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    {by_ : By} : SameStack s (s.start breaks opens by_) := by
  unfold start
  split
  · exact same_report s _ _
  · exact same_look s _
  · exact ⟨rfl, Nat.le_succ _⟩
  · exact ⟨rfl, Nat.le_succ _⟩

theorem same_unanswered (s : State) : SameStack s s.unanswered := by
  unfold unanswered
  split
  · exact same_start s _ _
  · exact same_throw s _ _

theorem same_stop (s : State) (reason : Stop) : SameStack s (s.stop reason) := by
  unfold stop
  dsimp only
  split
  · exact same_report s _ _
  · exact ⟨rfl, Nat.le_refl _⟩
  · exact ⟨rfl, Nat.le_refl _⟩
  · exact same_throw s _ _

theorem within_ask (s : State) (key : Nat) (v : Val) :
    Within (namesIn s.stack) s (s.ask key v) := by
  unfold ask
  dsimp only
  split
  · exact (same_report s _ _).within
  · exact ⟨List.Sublist.refl _, Nat.le_refl _⟩
  · exact (same_unanswered s).within

theorem within_reserve (s : State) {next : Id → State}
    (goes : ∀ id, Within (namesIn s.stack) s (next id)) :
    Within (namesIn s.stack) s (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact (same_report s _ _).within
  · exact goes _
  · exact (same_unanswered s).within

theorem numbered_begin (s : State) (breaks : Option Err) (p : Prog) :
    Numbered (namesIn s.stack) s (s.begin breaks p) := by
  cases p with
  | host => exact (same_start s breaks none).numbered
  | acquire release => exact (within_reserve s fun _ => (same_start s breaks _).within).numbered
  | finalizer cleanup =>
    exact (within_reserve s fun scope =>
      ⟨by rw [finalize]; simp [emit, namesIn_own], Nat.le_succ _⟩).numbered
  | stop reason => exact (same_stop s reason).numbered
  | ask key v => exact (within_ask s key v).numbered
  | raise e => exact (same_throw s _ _).numbered
  | call | handle | recover | tryFinally | ensuring | «scoped» => exact numbered_enter s _ _ _ rfl
  | _ => exact Within.numbered ⟨List.Sublist.refl _, Nat.le_refl _⟩

theorem numbered_answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog)))
    (reply : Reply) : Numbered (namesIn s.stack) s (s.answer step opens reply) := by
  cases reply with
  | pending => exact id
  | ok v =>
    cases opens with
    | none => exact (same_look (s.emit [.ended step (.ok v)]) _).numbered
    | some pair =>
      have same := same_look (State.emit { s.emit [.ended step (.ok v)] with
        stack := own pair.1 ⟨step, pair.2 v⟩ s.stack } [.owned step pair.1]) (.value v)
      exact Within.numbered ⟨by
        refine (congrArg namesIn same.stack).trans (namesIn_own _ _ _) ▸ List.Sublist.refl _,
        same.fresh⟩
  | fail e =>
    unfold answer
    dsimp only
    split
    · split
      · exact (same_look (s.emit [.ended step (.fail e)]) _).numbered
      · exact ((same_throw (s.emit [.ended step (.fail e)]) _ _).trans (same_look _ _)).numbered
    · exact (same_throw (s.emit [.ended step (.fail e)]) _ _).numbered

theorem same_hear (s : State) (cancel : Option Err) : SameStack s (s.hear cancel) := by
  unfold hear; split <;> exact ⟨rfl, Nat.le_refl _⟩

end State

/-! ## Every run -/

theorem distinct_step {s : State} (h : Distinct (namesIn s.stack) s.fresh) (i : Input) :
    Distinct (namesIn (step i s).stack) (step i s).fresh := by
  have heard := (State.same_hear s i.cancel).numbered h
  unfold step
  split
  · exact h
  · split
    · exact (State.same_look _ _).numbered heard
    · exact h
  · exact State.numbered_begin _ _ _ heard
  · exact State.numbered_answer _ _ _ _ heard
  · dsimp only
    split
    · exact heard
    · rename_i f k stack
      rw [stack] at heard
      exact State.numbered_pass { s.hear i.cancel with stack := k } _ f heard

/-- In every run, no two open blocks have the same number, and the next number is above them all. -/
theorem distinct_run (p : Prog) (world : List Input) :
    Distinct (namesIn (run p world).stack) (run p world).fresh := by
  have from_ : ∀ s : State, Distinct (namesIn s.stack) s.fresh →
      Distinct (namesIn (world.foldl (fun s i => step i s) s).stack)
        (world.foldl (fun s i => step i s) s).fresh := by
    induction world with
    | nil => exact fun _ h => h
    | cons i rest ih => exact fun _ h => ih _ (distinct_step h i)
  exact from_ _ ⟨List.nodup_nil, by simp [start, namesIn]⟩

end Cringle.Tracked
