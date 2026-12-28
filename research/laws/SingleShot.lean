import Std

namespace Cringle

/-- A synchronous bind can be reduced to one precomputed decision.
A stop ignores the continuation. A success selects one input before
seeing the continuation and returns its result unchanged. -/
def OneStep (F : Type → Type) [Bind F] : Prop :=
  ∀ {A B : Type} (x : F A),
    (∃ stopped : F B, ∀ k : A → F B, x >>= k = stopped) ∨
    (∃ a : A, ∀ k : A → F B, x >>= k = k a)

theorem optionOne : OneStep Option := by
  intro A B x
  cases x with
  | none => exact .inl ⟨none, fun _ => rfl⟩
  | some a => exact .inr ⟨a, fun _ => rfl⟩

theorem resultOne (E : Type) : OneStep (Except E) := by
  intro A B x
  cases x with
  | error e => exact .inl ⟨.error e, fun _ => rfl⟩
  | ok a => exact .inr ⟨a, fun _ => rfl⟩

local instance : Bind List where bind xs f := xs.flatMap f

theorem listBranches : ¬ OneStep List := by
  intro h
  rcases h (B := Bool) [true, false] with ⟨stopped, hstop⟩ | ⟨a, ha⟩
  · have different := (hstop (fun _ => [])).trans (hstop (fun b => [b])).symm
    contradiction
  · have different := ha (fun b => [b])
    cases a <;> contradiction

end Cringle
