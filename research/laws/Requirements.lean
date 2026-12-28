import Program

namespace Cringle

/-- The two kinds of stop and an open request are distinct, even if a
domain error happens to carry the same data as the request. -/
inductive Signal (Q E : Type) where
  | missing
  | failure (e : E)
  | request (q : Q)

/-- A row is a predicate. It can cover infinitely many argument values. -/
abbrev Row (Q E : Type) := Signal Q E → Prop

namespace Row
variable {Q E : Type}

def empty : Row Q E := fun _ => False
def union (r t : Row Q E) : Row Q E := fun s => r s ∨ t s

theorem union_empty (r : Row Q E) : union r empty = r := by
  funext s
  simp [union, empty]

theorem union_assoc (r t u : Row Q E) : union (union r t) u = union r (union t u) := by
  funext s
  simp [union, or_assoc]

theorem union_comm (r t : Row Q E) : union r t = union t r := by
  funext s
  simp [union, or_comm]

theorem union_self (r : Row Q E) : union r r = r := by
  funext s
  simp [union]

end Row

namespace Program
variable {Q E A B : Type} {Answer : Q → Type}

/-- Some sequence of typed answers leads to this value. -/
def returns (p : Program Answer E A) (a : A) : Prop :=
  match p with
  | .done b => b = a
  | .absent | .failed _ => False
  | .ask _ next => ∃ x, returns (next x) a

/-- A signal can be encountered under some sequence of typed answers.
A request itself counts even when its answer type is empty. -/
def may (p : Program Answer E A) : Row Q E :=
  match p with
  | .done _ => Row.empty
  | .absent => fun s => s = .missing
  | .failed e => fun s => s = .failure e
  | .ask q next => fun s => s = .request q ∨ ∃ x, may (next x) s

def Within (p : Program Answer E A) (r : Row Q E) : Prop :=
  ∀ s, may p s → r s

theorem weaken {p : Program Answer E A} {r t : Row Q E}
    (hp : Within p r) (inc : ∀ s, r s → t s) : Within p t :=
  fun s h => inc s (hp s h)

/-- The second half contributes only for results the first can produce. -/
theorem may_bind (p : Program Answer E A) (k : A → Program Answer E B) (s : Signal Q E) :
    may (bind p k) s ↔ may p s ∨ ∃ a, returns p a ∧ may (k a) s := by
  induction p with
  | ask q next ih =>
    simp only [bind, may, returns, ih]
    constructor
    · rintro (here | ⟨x, before | ⟨a, produced, after⟩⟩)
      · exact .inl (.inl here)
      · exact .inl (.inr ⟨x, before⟩)
      · exact .inr ⟨a, ⟨x, produced⟩, after⟩
    · rintro ((here | ⟨x, before⟩) | ⟨a, ⟨x, produced⟩, after⟩)
      · exact .inl here
      · exact .inr ⟨x, .inl before⟩
      · exact .inr ⟨x, .inr ⟨a, produced, after⟩⟩
  | _ => simp [bind, may, returns, Row.empty]

theorem within_bind {p : Program Answer E A} {k : A → Program Answer E B} {r t : Row Q E}
    (hp : Within p r) (hk : ∀ a, Within (k a) t) : Within (bind p k) (Row.union r t) := by
  intro s h
  rcases (may_bind p k s).mp h with before | ⟨a, _, after⟩
  · exact .inl (hp s before)
  · exact .inr (hk a s after)

/-- Following any answer cannot reveal a signal outside the row. -/
theorem after_answer {q : Q} {next : Answer q → Program Answer E A} {r : Row Q E}
    (hp : Within (.ask q next) r) (x : Answer q) : Within (next x) r :=
  fun s h => hp s (.inr ⟨x, h⟩)

theorem closed {p : Program Answer E A} (hp : Within p Row.empty) : ∃ a, p = .done a := by
  cases p with
  | done a => exact ⟨a, rfl⟩
  | absent => exact False.elim (hp .missing rfl)
  | failed e => exact False.elim (hp (.failure e) rfl)
  | ask q _ => exact False.elim (hp (.request q) (.inl rfl))

end Program
end Cringle
