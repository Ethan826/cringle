import CzeroView
/-! How the stack below a piece changes: `fill` and `remember`. -/
namespace Cringle.Tracked.Meaning

theorem fill_remember (owed : List (Id × Id × Prog)) (x : Exit) (k : Stack) :
    fill owed (remember x k) = remember x (fill owed k) := by
  unfold fill
  induction k with
  | nil => rfl
  | cons f k ih => each_frame f <;> simp_all [remember]

theorem view_fill (owed : List (Id × Id × Prog)) (k : Stack) : ∀ hidden,
    view hidden (fill owed k) = view hidden k := by
  unfold fill
  induction k with
  | nil => intro hidden; rfl
  | cons f k ih => intro hidden; each_frame f <;> cases hidden <;> simp_all [view]

/-- A scope that gets one more release is a scope whose page says so. -/
theorem fill_own (owed : List (Id × Id × Prog)) (scope r : Id) (c : Prog) (k : Stack) :
    State.own scope ⟨some r, c⟩ (fill owed k) = fill ((scope, r, c) :: owed) k := by
  unfold fill State.own
  rw [List.map_map]
  refine List.map_congr_left fun f _ => ?_
  each_frame f <;> first
    | rfl
    | (rename_i id _ _
       by_cases h : id = scope
       · simp [jobsOf, h]
       · simp [jobsOf, h, Ne.symm h])

/-- `remember` adds barriers only. -/
theorem filter_remember (x : Exit) (k : Stack) :
    (view none (remember x k)).filter (!·.isBarrier) = (view none k).filter (!·.isBarrier) := by
  induction k with
  | nil => rfl
  | cons f k ih => each_frame f <;> simp_all [remember, view]

/-- Where JavaScript replaced an exit, the code above is closed by it from then on. -/
theorem view_remember {x : Exit} (k : Stack) (allows : Allows (view none k) x) :
    norm (view none (remember x k)) = norm (.closing x :: view none k) := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    each_frame f <;> first
      | rfl
      | exact ih allows
      | (cases (show _ = _ from allows)
         simp [remember, view, norm, filter_remember])

theorem view_remember_head {x : Exit} {k : Stack} (allows : Allows (view none k) x) {y : Exit}
    (h : Allows (view none (remember x k)) y) : y = x := by
  rw [← allows_norm, view_remember k allows] at h
  simpa [norm, Allows] using h

/-- Below this stack, nothing that the piece above does can be seen: a block starts here, or the
whole run. -/
def Shuts (k : Stack) : Prop := ∀ x, remember x k = .closer x :: k

theorem grows_shut {k : Stack} (shuts : Shuts k) {r r' : Option Exit} {k' : Stack}
    (h : Grows r k r' k') : r = none → (r' = none ∧ k' = k) ∨ ∃ x, r' = some x ∧
      k' = .closer x :: k ∧ Allows (view none k) x := by
  induction h with
  | same => exact fun h => .inl ⟨h, rfl⟩
  | more _ allows ih =>
    intro none_
    rcases ih none_ with ⟨rfl, rfl⟩ | ⟨y, rfl, rfl, allowed⟩
    · exact .inr ⟨_, rfl, shuts _, allows⟩
    · exact .inr ⟨y, rfl, rfl, allowed⟩

/-- A frame that `remember` passes by. -/
def isPassedBy : Frame → Bool
  | .next _ | .tryCatch _ | .tryFinally .. | .inFinally .. | .closedCallee _ => true
  | _ => false

theorem allows_passed {f : Frame} (passed : isPassedBy f = true) {k : Stack} {x : Exit}
    (h : Allows (view none (f :: k)) x) (same : ∀ id y tail, f ≠ .inFinally id (.leave y) tail) :
    Allows (view none k) x := by
  each_frame f <;> first
    | exact absurd rfl (same _ _ _)
    | exact h
    | (cases passed; done)

theorem grows_trans_ {r r' r'' : Option Exit} {k k' k'' : Stack} (h : Grows r k r' k')
    (h' : Grows r' k' r'' k'') : Grows r k r'' k'' := by
  induction h' with
  | same => exact h
  | more _ allows ih => exact .more ih allows

/-- Under code that closes nothing, the stack changes in the same way with a frame on top. -/
theorem grows_passed {f : Frame} (passed : isPassedBy f = true)
    (same : ∀ id y tail, f ≠ .inFinally id (.leave y) tail) {r r' : Option Exit} {k k' : Stack}
    (h : Grows r (f :: k) r' k') : ∃ below, k' = f :: below ∧ Grows r k r' below := by
  generalize e : f :: k = whole at h
  induction h with
  | same => exact ⟨k, e.symm, .same⟩
  | @more _ _ x _ allows ih =>
    obtain ⟨below, rfl, grown⟩ := ih
    refine ⟨remember x below, ?_, .more grown (allows_passed passed allows same)⟩
    each_frame f <;> first | rfl | (cases passed; done)

/-- While a `finally` runs under an exit, only that exit is ever replaced. -/
theorem grows_inFinally {id : Id} {y : Exit} {tail : Tail} {r r' : Option Exit} {k k' : Stack}
    (allows : Allows (view none k) y)
    (h : Grows r (.inFinally id (.leave y) tail :: k) r' k') :
    ∃ below, k' = .inFinally id (.leave y) tail :: below ∧ Grows r k r' below ∧
      Allows (view none below) y := by
  generalize e : Frame.inFinally id (.leave y) tail :: k = whole at h
  induction h with
  | same => exact ⟨k, e.symm, .same, allows⟩
  | @more _ _ x _ allowed ih =>
    obtain ⟨below, rfl, grown, here_⟩ := ih
    cases (show x = y from allowed)
    refine ⟨remember y below, rfl, .more grown here_, ?_⟩
    rw [← allows_norm, view_remember _ here_]
    simp [norm, Allows]

end Cringle.Tracked.Meaning
