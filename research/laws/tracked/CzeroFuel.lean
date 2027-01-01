import CzeroShape
/-! More fuel gives the same answer. -/
namespace Cringle.Tracked.Meaning

/-- `a` runs out of fuel, or `b` does the same. -/
def Under {α : Type} (a b : Read α) : Prop :=
  ∀ page, a page = .error .outOfFuel ∨ a page = b page

theorem Under.refl {α : Type} (a : Read α) : Under a a := fun _ => .inr rfl

theorem Under.bind {α β : Type} {a b : Read α} {f g : α → Read β} (h : Under a b)
    (h' : ∀ x, Under (f x) (g x)) : Under (a >>= f) (b >>= g) := by
  intro page
  rcases h page with h | h
  · exact .inl (by simp [Bind.bind, StateT.bind, h, Except.bind])
  · cases r : a page with
    | error e => exact .inr (by simp [Bind.bind, StateT.bind, ← h, r, Except.bind])
    | ok x =>
      rcases h' x.1 x.2 with h' | h'
      · exact .inl (by simpa [Bind.bind, StateT.bind, r, Except.bind] using h')
      · exact .inr (by simpa [Bind.bind, StateT.bind, ← h, r, Except.bind] using h')

theorem Under.part {a b : Read Out} (h : Under a b) : Under (part a) (part b) := by
  unfold Meaning.part
  exact .bind (.refl _) fun _ => .bind h fun _ => .refl _

theorem Under.callee {a b : Read Out} (h : Under a b) : Under (callee a) (callee b) := by
  unfold Meaning.callee
  exact .bind (.refl _) fun _ => .bind h fun _ => .refl _

theorem Under.cleansUp {block : Id} {out : Out} {f g : Prog → Read Out}
    (h : ∀ p, Under (f p) (g p)) : ∀ jobs,
    Under (cleansUp block out f jobs) (cleansUp block out g jobs)
  | [] => .refl _
  | (r, c) :: rest => by
    have ih := Under.cleansUp h (block := block) (out := out) rest
    unfold Meaning.cleansUp
    dsimp only
    repeat' first
      | with_reducible exact Under.refl _
      | exact ih
      | with_reducible exact Under.part (h c)
      | with_reducible refine Under.bind ?_ fun _ => ?_
      | split

theorem reads_under : ∀ (n : Nat) (around : List Around) (p : Prog),
    Under (reads n around p) (reads (n + 1) around p)
  | 0, _, _ => fun _ => .inl rfl
  | n + 1, around, p => by
    have ih := reads_under n
    rw [reads, reads]
    cases p <;> dsimp only
    all_goals
      repeat' first
        | with_reducible exact Under.refl _
        | exact ih _ _
        | with_reducible refine Under.part ?_
        | with_reducible refine Under.callee ?_
        | with_reducible refine Under.cleansUp (fun _ => ?_) _
        | with_reducible refine Under.bind ?_ fun _ => ?_
        | split

/-- Once the reader has an answer, more fuel does not change it. -/
theorem reads_more {n m : Nat} (le : n ≤ m) {around : List Around} {p : Prog} {page : Page}
    (enough : reads n around p page ≠ .error .outOfFuel) :
    reads m around p page = reads n around p page := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rcases reads_under _ around p page with h | h
    · exact absurd (ih ▸ h) enough
    · rw [← h, ih]

end Cringle.Tracked.Meaning
