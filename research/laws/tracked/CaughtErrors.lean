import OpenCode
/-! Every error that a cleanup keeps for later is one that the library has caught.

When a block succeeds and its cleanup fails, the block keeps the errors and throws them as one
`CleanupError` at its end. This file proves, for every run, that the library had caught each of
them by then. So noting them again at the end records nothing. It needs nothing about the
reader or about a claim. -/
namespace Cringle.Tracked

/-- The errors that this block will throw as one, if it cleans up after a success. -/
def Frame.kept : Frame → List (Nat × Err)
  | .cleaning _ _ _ (.value _) errors => errors
  | _ => []

def keptIn (k : Stack) : List (Nat × Err) := k.flatMap Frame.kept

/-- The library has caught each of these. -/
def Caught (noticed : List Nat) (errors : List (Nat × Err)) : Prop :=
  ∀ e ∈ errors, e.1 ∈ noticed

/-- A rule loses no error that was caught, and each error that it adds to a block is caught. -/
structure Retains (before : List (Nat × Err)) (noticed : List Nat) (s' : State) : Prop where
  noticed : noticed ⊆ s'.noticed
  kept : ∀ e ∈ keptIn s'.stack, e ∈ before ∨ e.1 ∈ s'.noticed

theorem Retains.caught {before : List (Nat × Err)} {noticed : List Nat} {s' : State}
    (h : Retains before noticed s') (old : Caught noticed before) :
    Caught s'.noticed (keptIn s'.stack) := fun e m => by
  rcases h.kept e m with m | m
  · exact h.noticed (old e m)
  · exact m

theorem Retains.of_same {s s' : State} (noticed : s.noticed ⊆ s'.noticed)
    (stack : keptIn s'.stack = keptIn s.stack) : Retains (keptIn s.stack) s.noticed s' :=
  ⟨noticed, fun _ m => .inl (stack ▸ m)⟩

theorem Retains.trans {before : List (Nat × Err)} {noticed : List Nat} {b c : State}
    (h : Retains before noticed b) (h' : Retains (keptIn b.stack) b.noticed c) :
    Retains before noticed c :=
  ⟨fun _ m => h'.noticed (h.noticed m), fun e m => by
    rcases h'.kept e m with m | m
    · exact (h.kept e m).imp_right (h'.noticed ·)
    · exact .inr m⟩

theorem keptIn_own (scope : Id) (job : Job) (k : Stack) :
    keptIn (State.own scope job k) = keptIn k := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    show Frame.kept _ ++ keptIn (State.own scope job k) = Frame.kept f ++ keptIn k
    rw [ih]
    congr 1
    cases f with
    | guard id kind owed => cases kind <;> rfl
    | _ => rfl

theorem keptIn_remember (x : Exit) (k : Stack) : keptIn (remember x k) = keptIn k := by
  induction k with
  | nil => rfl
  | cons f k ih => cases f <;> simp_all [remember, keptIn, Frame.kept]

namespace State

theorem noticed_notice (s : State) (no : Nat) :
    s.noticed ⊆ (s.notice no).noticed ∧ no ∈ (s.notice no).noticed := by
  unfold notice
  split <;> simp_all [emit]

/-- An error that is caught already is not recorded again. -/
theorem notice_caught {s : State} {no : Nat} (caught : no ∈ s.noticed) : s.notice no = s := by
  simp [notice, caught]

theorem note_caught {s : State} {errors : List (Nat × Err)} (caught : Caught s.noticed errors) :
    (s.note errors).trace = s.trace ∧ (s.note errors).stack = s.stack ∧
      (s.note errors).aborted = s.aborted := by
  suffices errors.foldl (fun s e => s.notice e.1) s = s by
    unfold note; dsimp only; rw [this]; exact ⟨rfl, rfl, rfl⟩
  induction errors with
  | nil => rfl
  | cons e errors ih =>
    rw [List.foldl_cons, notice_caught (caught e (by simp))]
    exact ih fun e m => caught e (by simp [m])

theorem retains_notice (s : State) (no : Nat) : Retains (keptIn s.stack) s.noticed (s.notice no) :=
  .of_same (noticed_notice s no).1 (by rw [stack_notice])

theorem retains_note (s : State) (errors : List (Nat × Err)) :
    Retains (keptIn s.stack) s.noticed (s.note errors) := by
  suffices ∀ s : State,
      Retains (keptIn s.stack) s.noticed (errors.foldl (fun s e => s.notice e.1) s) from
    ⟨(this s).noticed, (this s).kept⟩
  induction errors with
  | nil => exact fun s => .of_same (fun _ m => m) rfl
  | cons e errors ih => exact fun s => (retains_notice s e.1).trans (ih _)

theorem retains_report (s : State) (x : Exit) (e : Err) :
    Retains (keptIn s.stack) s.noticed ((({ s with fresh := s.fresh + 1 }.emit
      [.raised s.fresh e .library]).note [(s.fresh, e)]).leave x) := by
  have h := retains_note ({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library])
    [(s.fresh, e)]
  exact ⟨h.noticed, h.kept⟩

theorem retains_look (s : State) (o : Out) : Retains (keptIn s.stack) s.noticed (s.look o) := by
  unfold look; split <;> exact .of_same (fun _ m => m) rfl

theorem retains_throw (s : State) (e : Err) (by_ : By) :
    Retains (keptIn s.stack) s.noticed (s.throw e by_) := .of_same (fun _ m => m) rfl

theorem retains_endBlock (s : State) (out : Out) :
    Retains (keptIn s.stack) s.noticed (s.endBlock out) := by
  unfold endBlock
  split
  · exact retains_report s _ _
  · exact (retains_note s _).trans (retains_report _ _ _)
  · exact retains_look s _

theorem retains_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    Retains (keptIn s.stack) s.noticed (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (retains_note s _).trans (retains_look _ _)
    · exact (retains_throw s _ _).trans (retains_endBlock _ _)
  · exact retains_endBlock s _

theorem retains_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)}
    (caught : ∀ v, out = .value v → Caught s.noticed errors) :
    Retains (keptIn s.stack) s.noticed (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil => exact retains_finish (s.emit [.left id kind .finished]) out errors
  | cons job rest =>
    refine ⟨fun _ m => m, fun e m => ?_⟩
    rcases List.mem_append.mp (show e ∈ Frame.kept _ ++ keptIn s.stack from m) with m | m
    · cases out with
      | value v => exact .inr (caught v rfl e m)
      | _ => simp [Frame.kept] at m
    · exact .inl m

theorem retains_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) :
    Retains (keptIn s.stack) s.noticed (s.recovered id reason pick next) := by
  unfold recovered
  dsimp only
  split
  · exact (retains_throw (s.emit [.closed id]) _ _).trans (retains_endBlock _ _)
  · exact retains_report (s.emit [.closed id]) _ _
  · exact retains_look (s.emit [.closed id]) _
  · exact .of_same (fun _ m => m) rfl

theorem retains_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    Retains (keptIn s.stack) s.noticed (s.endFinally id out tail result) := by
  unfold endFinally
  cases result <;> cases tail <;> cases out <;>
    exact .of_same (fun _ m => m) (by simp [go, emit, keptIn_remember])

/-- What a block has kept so far, and the error that its cleanup has just thrown. -/
theorem caught_more {s : State} {no : Nat} {e : Err} {errors : List (Nat × Err)}
    (caught : Caught s.noticed errors) :
    Caught (s.notice no).noticed (errors ++ [(no, e)]) := fun e' m => by
  rcases List.mem_append.mp m with m | m
  · exact (noticed_notice s no).1 (caught e' m)
  · obtain rfl := List.mem_singleton.mp m
    exact (noticed_notice s no).2

theorem retains_pass {s : State} {f : Frame} (o : Out)
    (caught : Caught s.noticed (keptIn (f :: s.stack))) :
    Retains (keptIn s.stack) s.noticed (s.pass o f) := by
  have same {s' : State} (noticed : s'.noticed = s.noticed) (stack : s'.stack = s.stack) :
      Retains (keptIn s.stack) s.noticed s' :=
    .of_same (by rw [noticed]; exact fun _ m => m) (by rw [stack])
  cases f with
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Retains _ s.noticed (if to = some id then _ else _)
        split
        · exact retains_recovered s id reason _ next
        · exact same rfl rfl
      | _ => exact same rfl rfl
    | _ => exact same rfl rfl
  | clause id =>
    cases o with
    | leave x => exact same rfl rfl
    | _ => exact retains_look (s.emit [.answered id _]) _
  | tryFinally id cleanup tail => exact .of_same (fun _ m => m) rfl
  | inFinally id out tail => exact retains_endFinally s id out tail o
  | closer x =>
    cases o with
    | thrown no e => exact ⟨(retains_note s [(no, e)]).noticed, (retains_note s [(no, e)]).kept⟩
    | _ => exact same rfl rfl
  | guard id kind owed =>
    have none (noticed : List Nat) : Caught noticed [] := fun _ m => absurd m List.not_mem_nil
    cases o with
    | thrown no e =>
      exact (retains_notice s no).trans
        (retains_tidy (s := (s.notice no).emit [.clean id kind _]) fun _ _ => none _)
    | _ => exact retains_tidy (s := s.emit [.clean id kind _]) fun _ _ => none _
  | cleaning id kind owed out errors =>
    have own : ∀ v, out = .value v → Caught s.noticed errors := by
      rintro v rfl e m
      exact caught e (List.mem_append.mpr (.inl m))
    cases o with
    | thrown no e =>
      cases out with
      | value v =>
        exact (retains_notice s no).trans (retains_tidy fun _ _ => caught_more (own v rfl))
      | _ => exact (retains_note s _).trans (retains_tidy (by simp))
    | _ => cases out <;> exact retains_tidy own
  | _ => cases o <;> exact same rfl rfl

theorem retains_begin (s : State) (breaks : Option Err) (p : Prog) :
    Retains (keptIn s.stack) s.noticed (s.begin breaks p) := by
  have start_ (breaks : Option Err) (opens : Option (Id × (Val → Prog))) {by_ : By} :
      Retains (keptIn s.stack) s.noticed (s.start breaks opens by_) := by
    unfold start
    split
    · exact retains_report s _ _
    · exact retains_look s _
    · exact .of_same (fun _ m => m) rfl
    · exact .of_same (fun _ m => m) rfl
  have unanswered_ : Retains (keptIn s.stack) s.noticed s.unanswered := by
    unfold unanswered
    split
    · exact start_ _ none
    · exact retains_throw s _ _
  have reserve_ {next : Id → State} (goes : ∀ id, Retains (keptIn s.stack) s.noticed (next id)) :
      Retains (keptIn s.stack) s.noticed (s.reserve next) := by
    unfold reserve
    dsimp only
    split
    · exact retains_report s _ _
    · exact goes _
    · exact unanswered_
  cases p with
  | host => exact start_ breaks none
  | acquire release => exact reserve_ fun _ => start_ breaks _
  | finalizer cleanup =>
    exact reserve_ fun scope => .of_same (fun _ m => m) (keptIn_own _ _ _)
  | stop reason =>
    unfold begin stop
    dsimp only
    split <;> first
      | exact retains_report s _ _
      | exact retains_throw s _ _
      | exact .of_same (fun _ m => m) rfl
  | ask key v =>
    unfold begin ask
    dsimp only
    split
    · exact retains_report s _ _
    · exact .of_same (fun _ m => m) rfl
    · exact unanswered_
  | raise e => exact retains_throw s _ _
  | _ => exact .of_same (fun _ m => m) rfl

theorem retains_answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog)))
    (reply : Reply) : Retains (keptIn s.stack) s.noticed (s.answer step opens reply) := by
  cases reply with
  | pending => exact .of_same (fun _ m => m) rfl
  | ok v =>
    cases opens with
    | none => exact retains_look (s.emit [.ended step (.ok v)]) _
    | some pair =>
      refine Retains.trans (b := State.emit { s.emit [.ended step (.ok v)] with
        stack := own pair.1 ⟨step, pair.2 v⟩ s.stack } [.owned step pair.1])
        (.of_same (fun _ m => m) (keptIn_own _ _ _)) (retains_look _ _)
  | fail e =>
    unfold answer
    dsimp only
    split
    · split
      · exact retains_look (s.emit [.ended step (.fail e)]) _
      · exact (retains_throw (s.emit [.ended step (.fail e)]) _ _).trans (retains_look _ _)
    · exact retains_throw (s.emit [.ended step (.fail e)]) _ _

theorem hear_noticed (s : State) (cancel : Option Err) :
    (s.hear cancel).noticed = s.noticed := (hear_same s cancel).2.2.1

end State

/-! ## Every run -/

/-- The library has caught every error that an open block keeps. -/
def KeepsCaught (s : State) : Prop := Caught s.noticed (keptIn s.stack)

theorem keepsCaught_hear {s : State} (h : KeepsCaught s) (cancel : Option Err) :
    KeepsCaught (s.hear cancel) := by
  obtain ⟨_, stack, noticed, _⟩ := State.hear_same s cancel
  unfold KeepsCaught
  rw [stack, noticed]
  exact h

theorem keepsCaught_step {s : State} (h : KeepsCaught s) (i : Input) :
    KeepsCaught (step i s) := by
  have heard := keepsCaught_hear h i.cancel
  unfold step
  split
  · exact h
  · split
    · exact (State.retains_look _ _).caught heard
    · exact h
  · exact (State.retains_begin _ _ _).caught heard
  · exact (State.retains_answer _ _ _ _).caught heard
  · dsimp only
    split
    · exact heard
    · rename_i f k stack
      unfold KeepsCaught at heard
      rw [stack] at heard
      exact (State.retains_pass (s := { s.hear i.cancel with stack := k }) _ heard).caught
        fun e m => heard e (List.mem_append.mpr (.inr m))

/-- In every run, the library has caught each error that a block keeps for its end. -/
theorem keepsCaught_run (p : Prog) (world : List Input) : KeepsCaught (run p world) := by
  have from_ : ∀ s : State, KeepsCaught s →
      KeepsCaught (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h => h
    | cons i rest ih => exact fun _ h => ih _ (keepsCaught_step h i)
  exact from_ _ fun _ m => absurd m List.not_mem_nil

end Cringle.Tracked
