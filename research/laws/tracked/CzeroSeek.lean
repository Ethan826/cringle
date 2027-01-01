import CzeroView
import OpenCode
/-! What the machine finds on the stack is what the reader finds in its view. -/
namespace Cringle.Tracked.Meaning

def SameTaker : Sought → Taker → Prop
  | .refused x, .forbidden y => x = y
  | .found (.recover id ..) false, .recovery id' => id = id'
  | .nothing false, .wholeRun => True
  | .found _ true, .nobody | .nothing true, .nobody => True
  | _, _ => False

/-- `want` takes exactly the recoveries that do not pass this stop on. -/
structure WantsStop (s : Stop) (want : Frame → Bool) : Prop where
  recover : ∀ id selects next, want (.recover id selects next) = decide (selects s ≠ .passes)
  other : ∀ f, (∀ id selects next, f ≠ .recover id selects next) → want f = false

theorem taker_cleanup (want : Frame → Bool) (k : Stack) : ∀ hidden,
    SameTaker (seek want true hidden k) .nobody := by
  induction k with
  | nil => intro hidden; cases hidden <;> trivial
  | cons f k ih =>
    intro hidden
    each_frame f <;> cases hidden <;> simp only [seek, ite_true] <;> (try split) <;> first
      | exact ih _
      | trivial

theorem view_taker {s : Stop} {want : Frame → Bool} (wants : WantsStop s want) (k : Stack) :
    ∀ hidden, SameTaker (seek want false hidden k) (takerOf s (view hidden k)) := by
  induction k with
  | nil => intro hidden; cases hidden <;> trivial
  | cons f k ih =>
    intro hidden
    by_cases r : ∃ id selects next, f = .recover id selects next
    · obtain ⟨id, selects, next, rfl⟩ := r
      cases hidden with
      | some h => exact ih _
      | none =>
        by_cases p : selects s = .passes
        · simpa [seek, view, takerOf, wants.recover, p] using ih none
        · simp [seek, view, takerOf, wants.recover, p, SameTaker]
    · have no := wants.other f fun id selects next h => r ⟨id, selects, next, h⟩
      each_frame f <;> cases hidden <;>
        simp only [seek, view, takerOf, no, Bool.false_eq_true, ite_false] <;> first
        | exact ih _
        | exact taker_cleanup _ _ _
        | rfl
        | exact absurd ⟨_, _, _, rfl⟩ r

def SameScope (k : Stack) : Sought → Found Id → Prop
  | .refused x, .forbidden y => x = y
  | .nothing _, .nobody => True
  | .found (.guard id ..) _, .found id' => id = id' ∧ id ∈ namesIn k
  | _, _ => False

structure WantsScope (want : Frame → Bool) : Prop where
  scope : ∀ id owed, want (.guard id .scope owed) = true
  other : ∀ f, (∀ id owed, f ≠ .guard id .scope owed) → want f = false

theorem SameScope.cons {k : Stack} {s : Sought} {a : Found Id} (h : SameScope k s a) (f : Frame) :
    SameScope (f :: k) s a := by
  unfold SameScope at h ⊢
  split at h <;> first | trivial | exact h | skip
  refine ⟨h.1, ?_⟩
  have m := h.2
  unfold namesIn at m ⊢
  rw [List.filterMap_cons]
  split
  · exact m
  · exact List.mem_cons_of_mem _ m

theorem view_scope {want : Frame → Bool} (wants : WantsScope want) (k : Stack) :
    ∀ inCleanup hidden, SameScope k (seek want inCleanup hidden k)
      (scopeOf inCleanup (view hidden k)) := by
  induction k with
  | nil => intro c hidden; cases hidden <;> trivial
  | cons f k ih =>
    intro c hidden
    by_cases r : ∃ id owed, f = .guard id .scope owed
    · obtain ⟨id, owed, rfl⟩ := r
      cases hidden with
      | some h => exact (ih _ _).cons _
      | none => simp [seek, view, scopeOf, wants.scope, SameScope, namesIn, Frame.name]
    · have no := wants.other f fun id owed h => r ⟨id, owed, h⟩
      each_frame f <;> cases hidden <;> cases c <;>
        simp only [seek, view, scopeOf, no, Bool.false_eq_true, ite_false, ite_true] <;> first
        | exact (ih _ _).cons _
        | rfl
        | exact absurd ⟨_, _, rfl⟩ r

/-- The machine and the reader find the same handler. Its clause runs in what surrounds the
handler, and in cleanup if cleanup lies between the request and the handler. -/
def SameHandler (inCleanup : Bool) (k : Stack) :
    Sought → Found (Id × (Val → Prog) × List Around) → Prop
  | .refused x, .forbidden y => x = y
  | .nothing _, .nobody => True
  | .found (.handle id _ clause) _, .found (id', clause', outside) =>
    id = id' ∧ clause = clause' ∧ id ∈ namesIn k ∧
      norm outside = norm (if inCleanup then .cleanup :: view (some id) k else view (some id) k)
  | _, _ => False

structure WantsKey (key : Nat) (want : Frame → Bool) : Prop where
  handle : ∀ id key' clause, want (.handle id key' clause) = decide (key = key')
  other : ∀ f, (∀ id key' clause, f ≠ .handle id key' clause) → want f = false

/-- A frame that a hidden view looks through changes nothing. -/
theorem SameHandler.cons {c : Bool} {k : Stack} {s : Sought}
    {a : Found (Id × (Val → Prog) × List Around)} (h : SameHandler c k s a) (f : Frame)
    (through : ∀ id ∈ namesIn k, norm (if c then .cleanup :: view (some id) (f :: k)
        else view (some id) (f :: k)) =
      norm (if c then .cleanup :: view (some id) k else view (some id) k)) :
    SameHandler c (f :: k) s a := by
  unfold SameHandler at h ⊢
  split at h <;> first | trivial | exact h | skip
  obtain ⟨rfl, rfl, m, same⟩ := h
  refine ⟨rfl, rfl, ?_, same.trans (through _ m).symm⟩
  unfold namesIn at m ⊢
  rw [List.filterMap_cons]
  split
  · exact m
  · exact List.mem_cons_of_mem _ m

theorem SameHandler.cleaning {c : Bool} {k : Stack} {s : Sought}
    {a : Found (Id × (Val → Prog) × List Around)} (h : SameHandler true k s a)
    {id kind owed out errors} :
    SameHandler c (.cleaning id kind owed out errors :: k) s a := by
  unfold SameHandler at h ⊢
  split at h <;> first | trivial | exact h | skip
  obtain ⟨rfl, rfl, m, same⟩ := h
  refine ⟨rfl, rfl, ?_, same.trans ?_⟩
  · simp only [namesIn, List.filterMap_cons, Frame.name]
    exact List.mem_cons_of_mem _ m
  · cases c <;> simp [view, norm]

theorem view_handler {key : Nat} {want : Frame → Bool} (wants : WantsKey key want) (k : Stack) :
    (namesIn k).Nodup → ∀ inCleanup hidden,
      SameHandler inCleanup k (seek want inCleanup hidden k)
        (handlerOf key inCleanup (view hidden k)) := by
  induction k with
  | nil => intro _ c hidden; cases hidden <;> trivial
  | cons f k ih =>
    intro once c hidden
    have less : (namesIn k).Nodup := by
      unfold namesIn at once ⊢
      rw [List.filterMap_cons] at once
      split at once
      · exact once
      · exact (List.nodup_cons.mp once).2
    have ih := ih less
    by_cases r : ∃ id key' clause, f = .handle id key' clause
    · obtain ⟨id, key', clause, rfl⟩ := r
      have apart : ∀ other ∈ namesIn k, id ≠ other := by
        simp only [namesIn, List.filterMap_cons, Frame.name] at once
        exact fun other m same => (List.nodup_cons.mp once).1 (same ▸ m)
      have through (d : Bool) : ∀ other ∈ namesIn k,
          norm (if d then .cleanup :: view (some other) (.handle id key' clause :: k)
            else view (some other) (.handle id key' clause :: k)) =
          norm (if d then .cleanup :: view (some other) k else view (some other) k) := by
        intro other m
        simp [view, apart other m]
      cases hidden with
      | some h =>
        have := (ih c (if id = h then none else some h)).cons _ (through c)
        have flip : (if h = id then none else some h) = if id = h then none else some h := by
          by_cases e : id = h
          · simp [e]
          · simp [e, Ne.symm e]
        simpa [seek, view, flip] using this
      | none =>
        by_cases e : key = key'
        · simp [seek, view, handlerOf, wants.handle, e, SameHandler, namesIn, Frame.name]
        · simpa [seek, view, handlerOf, wants.handle, e] using (ih c none).cons _ (through c)
    · have no := wants.other f fun id key' clause h => r ⟨id, key', clause, h⟩
      each_frame f <;> cases hidden <;> cases c <;>
        simp only [seek, view, handlerOf, no, Bool.false_eq_true, ite_false, ite_true] <;> first
        | exact absurd ⟨_, _, _, rfl⟩ r
        | exact (ih _ _).cleaning
        | exact (ih _ _).cons _ fun _ _ => by simp [view, norm]
        | rfl

end Cringle.Tracked.Meaning
