import ReaderFrames
import OwnsAtOnce
/-! Who owes what: the invariant for C2b (Balance.lean).

The ledger says that each resource belongs to one scope, and was released once or is still owed.
For each scope on the stack it has the resources that the scope still owes, newest first. The
trace says the same (`owes`). Only four events touch the ledger: `owned`, `release`, `left` of a
scope and `settled`. The other lemmas say how each of the four changes it. -/
namespace Cringle.Tracked

/-- The scopes on the stack, innermost first, with the resources that each one still owes. -/
def scopesOf : Stack → List (Id × List Id)
  | .guard id .scope owed :: k | .cleaning id .scope owed _ _ :: k =>
    (id, owed.filterMap (·.resource)) :: scopesOf k
  | _ :: k => scopesOf k
  | [] => []

/-- The ledger agrees with the trace. -/
structure Ledger (t : Trace) (fresh : Nat) (scopes : List (Id × List Id)) : Prop where
  inOrder : releasesInOrder t = true
  /-- The trace says of each scope what the scope still owes. -/
  owed : ∀ entry ∈ scopes, owes entry.1 t = entry.2
  /-- Each scope is there once. -/
  scopesOnce : (scopes.map (·.1)).Nodup
  /-- A resource that was opened is owed or was released, and no other one is. -/
  balance : ∀ r, attempts r t + (scopes.flatMap (·.2)).count r = (opened t).count r
  openedOnce : (opened t).Nodup
  scopesUsed : ∀ entry ∈ scopes, entry.1 < fresh
  ownersUsed : ∀ r scope, Event.owned r scope ∈ t → r < fresh ∧ scope < fresh

/-! ## One event and the ledger -/

/-- The check of C2b at one event. -/
def orderedAt (past : Trace) (e : Event) : Bool :=
  match e with
  | .owned _ scope => nearestScope (read past).layers = some scope
  | .release r scope =>
    (owes scope past).head? = some r &&
      match (read past).layers with
      | .cleaning b .scope _ _ :: _ => b = scope
      | _ => false
  | .left scope .scope _ => owes scope past = []
  | .settled .. => (opened past).all (attempts · past = 1)
  | _ => true

theorem inOrder_iff (t : Trace) : releasesInOrder t = true ↔
    ∀ past e future, t = past ++ e :: future → orderedAt past e = true := by
  rw [releasesInOrder, atEach_iff]
  constructor <;> intro h past e future split <;> have := h past e future split <;>
    cases e <;> first | exact this | (rename_i kind _; cases kind <;> exact this)

theorem inOrder_snoc {t : Trace} {e : Event} (h : releasesInOrder t = true)
    (new : orderedAt t e = true) : releasesInOrder (t ++ [e]) = true := by
  rw [inOrder_iff] at *
  intro past e' future split
  rcases List.append_eq_append_iff.mp split with ⟨rest, hpast, more⟩ | ⟨rest, ht, more⟩
  · cases rest <;> simp_all
  · cases rest with
    | nil => simp_all
    | cons f rest =>
      simp only [List.cons_append, List.cons.injEq] at more
      obtain ⟨rfl, _⟩ := more
      exact h past e' rest ht

/-- These events do not touch the ledger. -/
def isNeutral : Event → Bool
  | .owned .. | .release .. | .left _ .scope _ | .settled .. => false
  | _ => true

theorem owes_snoc (scope : Id) (t : Trace) (e : Event) : owes scope (t ++ [e]) =
    match e with
    | .owned r b => if b = scope then r :: owes scope t else owes scope t
    | .release r _ => (owes scope t).erase r
    | _ => owes scope t := by
  simp only [owes, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> rfl

namespace Ledger
variable {t : Trace} {fresh fresh' : Nat} {scopes : List (Id × List Id)}

/-- An event after which the counts are the same. -/
theorem same (h : Ledger t fresh scopes) (e : Event) (ordered : orderedAt t e = true)
    (calm : ∀ r scope, e ≠ .owned r scope ∧ e ≠ .release r scope) (later : fresh ≤ fresh') :
    Ledger (t ++ [e]) fresh' scopes := by
  have owes_ (scope : Id) : owes scope (t ++ [e]) = owes scope t := by
    rw [owes_snoc]
    cases e <;> first | rfl | simp at calm
  have opened_ : opened (t ++ [e]) = opened t := by
    cases e <;> first | simp [opened]; done | simp at calm
  have attempts_ (r : Id) : attempts r (t ++ [e]) = attempts r t := by
    cases e <;> first | simp [attempts, List.countP_append]; done | simp at calm
  refine ⟨inOrder_snoc h.inOrder ordered, fun entry m => (owes_ _).trans (h.owed entry m),
    h.scopesOnce, fun r => by rw [attempts_, opened_]; exact h.balance r, opened_ ▸ h.openedOnce,
    fun entry m => Nat.lt_of_lt_of_le (h.scopesUsed entry m) later, fun r scope m => ?_⟩
  rcases List.mem_append.mp m with m | m
  · exact ⟨Nat.lt_of_lt_of_le (h.ownersUsed r scope m).1 later,
      Nat.lt_of_lt_of_le (h.ownersUsed r scope m).2 later⟩
  · exact absurd (List.mem_singleton.mp m).symm (calm r scope).1

theorem neutral (h : Ledger t fresh scopes) (more : Trace) (quiet : more.all isNeutral = true)
    (later : fresh ≤ fresh') : Ledger (t ++ more) fresh' scopes := by
  induction more generalizing t fresh with
  | nil =>
    simpa using (⟨h.inOrder, h.owed, h.scopesOnce, h.balance, h.openedOnce,
      fun entry m => Nat.lt_of_lt_of_le (h.scopesUsed entry m) later, fun r scope m =>
        ⟨Nat.lt_of_lt_of_le (h.ownersUsed r scope m).1 later,
          Nat.lt_of_lt_of_le (h.ownersUsed r scope m).2 later⟩⟩ : Ledger t fresh' scopes)
  | cons e more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at quiet
    have first : Ledger (t ++ [e]) fresh scopes := by
      refine h.same e ?_ ?_ (Nat.le_refl _)
      · have quiet := quiet.1
        unfold isNeutral at quiet
        split at quiet <;> try contradiction
        unfold orderedAt
        split <;> simp_all
      · rintro r scope
        constructor <;> rintro rfl <;> simp [isNeutral] at quiet
    simpa using ih first quiet.2 later

/-- A new scope owes nothing. Its number is new, so no resource named it before. -/
theorem open_ (h : Ledger t fresh scopes) : Ledger t (fresh + 1) ((fresh, []) :: scopes) := by
  have none : owes fresh t = [] := by
    have unnamed := fun r m => Nat.lt_irrefl _ (h.ownersUsed r fresh m).2
    clear h
    suffices ∀ t : Trace, (∀ r, Event.owned r fresh ∉ t) → owes fresh t = [] from this t unnamed
    intro t
    unfold owes
    induction t with
    | nil => exact fun _ => rfl
    | cons e t ih =>
      intro unnamed
      have rest := ih fun r m => unnamed r (List.mem_cons_of_mem _ m)
      cases e with
      | owned r scope =>
        have other : scope ≠ fresh := by
          rintro rfl
          exact unnamed r List.mem_cons_self
        simpa [other] using rest
      | _ => simpa using rest
  have old := h.neutral [] rfl (Nat.le_succ _)
  rw [List.append_nil] at old
  refine ⟨h.inOrder, ?_, ?_, by simpa using h.balance, h.openedOnce, ?_, old.ownersUsed⟩
  · intro entry m
    rcases List.mem_cons.mp m with rfl | m
    · exact none
    · exact h.owed entry m
  · refine List.nodup_cons.mpr ⟨fun m => ?_, h.scopesOnce⟩
    obtain ⟨entry, m, same⟩ := List.mem_map.mp m
    exact Nat.lt_irrefl _ (same ▸ h.scopesUsed entry m)
  · intro entry m
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.lt_succ_self _
    · exact old.scopesUsed entry m

/-- A scope that owes nothing may end. -/
theorem close {id : Id} (h : Ledger t fresh ((id, []) :: scopes)) (how : Ending) :
    Ledger (t ++ [.left id .scope how]) fresh scopes := by
  have before : Ledger t fresh scopes :=
    ⟨h.inOrder, fun entry m => h.owed entry (List.mem_cons_of_mem _ m),
      (List.nodup_cons.mp h.scopesOnce).2, by simpa using h.balance, h.openedOnce,
      fun entry m => h.scopesUsed entry (List.mem_cons_of_mem _ m), h.ownersUsed⟩
  exact before.same _ (by simpa [orderedAt] using h.owed (id, []) List.mem_cons_self)
    (by simp) (Nat.le_refl _)

/-- A resource is owed at most once. -/
theorem owedOnce (h : Ledger t fresh scopes) (r : Id) : (scopes.flatMap (·.2)).count r ≤ 1 := by
  have one := List.nodup_iff_count.mp h.openedOnce r
  have := h.balance r
  omega

/-- The innermost scope cleans up, and releases its newest resource. -/
theorem release {id r : Id} {rest : List Id} (h : Ledger t fresh ((id, r :: rest) :: scopes))
    {out : Out} {failed : List Nat} {below : List Layer}
    (cleans : (read t).layers = .cleaning id .scope out failed :: below) :
    Ledger (t ++ [.release r id]) fresh ((id, rest) :: scopes) := by
  have owesNow := h.owed (id, r :: rest) List.mem_cons_self
  have once := h.owedOnce r
  have opened_ : opened (t ++ [.release r id]) = opened t := by simp [opened]
  refine ⟨inOrder_snoc h.inOrder (by simp [orderedAt, cleans, show owes id t = _ from owesNow]),
    ?_, h.scopesOnce, ?_, opened_ ▸ h.openedOnce, ?_, ?_⟩
  · intro entry m
    rw [owes_snoc]
    rcases List.mem_cons.mp m with rfl | m
    · simp [show owes id t = _ from owesNow]
    · show (owes entry.1 t).erase r = entry.2
      rw [h.owed entry (List.mem_cons_of_mem _ m)]
      refine List.erase_of_not_mem fun other => ?_
      have : 0 < (scopes.flatMap (·.2)).count r :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨entry, m, other⟩)
      simp [List.count_append] at once
      omega
  · intro r'
    have := h.balance r'
    rw [opened_, ← this]
    simp only [attempts, List.countP_append, List.flatMap_cons, List.count_append, List.count_cons,
      List.countP_cons, List.countP_nil, List.cons_append]
    by_cases same : r' = r
    · subst same; simp; omega
    · have other : ¬ r = r' := fun h => same h.symm
      simp [same, other]
  · intro entry m
    rcases List.mem_cons.mp m with rfl | m
    · exact h.scopesUsed (id, r :: rest) List.mem_cons_self
    · exact h.scopesUsed entry (List.mem_cons_of_mem _ m)
  · intro r' scope m
    exact h.ownersUsed r' scope (by simpa using m)

/-- The nearest scope takes over a new resource. -/
theorem own {before after : List (Id × List Id)} {scope r : Id} {owed : List Id}
    (h : Ledger t fresh (before ++ (scope, owed) :: after)) (new : r ∉ opened t)
    (used : r < fresh') (later : fresh ≤ fresh')
    (nearest : nearestScope (read t).layers = some scope) :
    Ledger (t ++ [.owned r scope]) fresh' (before ++ (scope, r :: owed) :: after) := by
  have opened_ : opened (t ++ [.owned r scope]) = opened t ++ [r] := by simp [opened]
  have once := h.scopesOnce
  have member := h.scopesUsed (scope, owed) (by simp)
  have owes_ (entry : Id × List Id) (m : entry ∈ before ∨ entry ∈ after) :
      owes entry.1 (t ++ [.owned r scope]) = entry.2 := by
    have other : scope ≠ entry.1 := by
      rintro rfl
      simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
        List.mem_map] at once
      rcases m with m | m
      · exact once.2.2 _ ⟨entry, m, rfl⟩ _ List.mem_cons_self rfl
      · exact once.2.1.1 ⟨entry, m, rfl⟩
    rw [owes_snoc]
    simp only [other, ite_false]
    exact h.owed entry (by rcases m with m | m <;> simp [m])
  refine ⟨inOrder_snoc h.inOrder (by simpa [orderedAt] using nearest), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro entry m
    rcases List.mem_append.mp m with m | m
    · exact owes_ entry (.inl m)
    · rcases List.mem_cons.mp m with rfl | m
      · rw [owes_snoc]
        simpa using h.owed (scope, owed) (by simp)
      · exact owes_ entry (.inr m)
  · simpa using once
  · intro r'
    have := h.balance r'
    rw [opened_]
    simp only [attempts, List.countP_append, List.flatMap_append, List.flatMap_cons,
      List.count_append, List.count_cons, List.countP_cons, List.countP_nil, List.cons_append,
      List.count_nil] at this ⊢
    simp only [Bool.false_eq_true, ite_false]
    omega
  · rw [opened_]
    simp only [List.nodup_append, h.openedOnce, List.mem_singleton]
    refine ⟨trivial, by simp, fun a m b same => ?_⟩
    rintro rfl
    exact new (same ▸ m)
  · intro entry m
    refine Nat.lt_of_lt_of_le ?_ later
    rcases List.mem_append.mp m with m | m
    · exact h.scopesUsed entry (by simp [m])
    · rcases List.mem_cons.mp m with rfl | m
      · exact member
      · exact h.scopesUsed entry (by simp [m])
  · intro r' scope' m
    rcases List.mem_append.mp m with m | m
    · exact ⟨Nat.lt_of_lt_of_le (h.ownersUsed _ _ m).1 later,
        Nat.lt_of_lt_of_le (h.ownersUsed _ _ m).2 later⟩
    · obtain ⟨rfl, rfl⟩ := Event.owned.inj (List.mem_singleton.mp m)
      exact ⟨used, Nat.lt_of_lt_of_le member later⟩

/-- A run that settles owes nothing. -/
theorem settle (h : Ledger t fresh []) (primary : Primary) (errors : List (Nat × Err)) :
    Ledger (t ++ [.settled primary errors]) fresh [] := by
  refine h.same _ ?_ (by simp) (Nat.le_refl _)
  simp only [orderedAt, List.all_eq_true, decide_eq_true_eq]
  intro r m
  have := h.balance r
  have one := List.nodup_iff_count.mp h.openedOnce r
  have some := List.count_pos_iff.mpr m
  simp only [List.flatMap_nil, List.count_nil] at this
  omega

end Ledger

end Cringle.Tracked
