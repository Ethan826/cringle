import CzeroSteps
/-! The last step of a block without `part`, and how the surroundings follow the stack. -/
namespace Cringle.Tracked.Meaning

/-- The last step of a block whose frame is at the top: one event, and the page fits again. The
reader may have changed `replaced` before it. -/
theorem Fits.leaves {page : Page} {s : State} {i : Input} {rest : List Input} {k k' : Stack}
    {around inner : List Around} (h : Fits page s (i :: rest) k inner) (r : Option Exit)
    {e : Event} {m : Mode}
    (moved : step i s = { s.hear i.cancel with stack := fill page.owed k', mode := m }.emit [e])
    (noise : ∀ r, e ≠ .cancel r)
    (near : norm (surrounds r around) = norm (Meaning.view none k')) :
    ∃ q, event e { page with replaced := r } = .ok ((), q) ∧ q.replaced = r ∧
      q.owed = page.owed ∧ Fits q (step i s) rest k' around := by
  obtain ⟨_, _, fresh, noticed, errors⟩ := hear_keeps s i.cancel
  have syncs := h.syncs (k' := k) (around' := inner)
    (t := { s.hear i.cancel with stack := fill page.owed k, mode := m })
    (by rw [moved]; exact ⟨e, [], rfl, noise⟩) rfl rfl fresh noticed errors rfl h.around
  have owed : (Meaning.hears page).owed = page.owed := by rw [hears_other]
  have syncs' := syncs.restack (k' := k') (inner := around) r
    (t' := { s.hear i.cancel with stack := fill page.owed k', mode := m })
    rfl rfl rfl rfl rfl (by rw [owed]) near
  obtain ⟨q, read, last, rep, owes⟩ := syncs'.emit (e := e)
    (by rw [← moved]; exact pre_after _ _)
  refine ⟨q, ?_, rep, owes.trans owed, Syncs.fits (by rw [moved] at last ⊢; exact last) h.reached⟩
  unfold event
  rw [bind_ok (hear_eq _), hears_replaced]
  exact read

/-- While the stack grows under a piece, the reader's `replaced` says what the machine's stack
says. -/
theorem grows_around {r r' : Option Exit} {k k' : Stack} {around : List Around}
    (h : Grows r k r' k') (near : norm (surrounds r around) = norm (view none k)) :
    norm (surrounds r' around) = norm (view none k') := by
  induction h with
  | same => exact near
  | @more r0 k0 x _ allows ih =>
    rw [view_remember _ allows]
    cases r0 with
    | none => exact norm_cons ih _
    | some y =>
      have same : x = y := by
        rw [← allows_norm, ← ih, allows_norm] at allows
        exact allows
      subst same
      exact ((norm_barrier (a := .closing x) rfl around).trans
        (norm_barrier (a := .closing x) rfl (.closing x :: around)).symm).trans (norm_cons ih _)

/-- What can leave the code here, as the reader says it and as the machine's stack says it. -/
theorem allows_near {a b : List Around} (near : norm a = norm b) {x : Exit} (h : Allows a x) :
    Allows b x := by
  rw [← allows_norm, ← near, allows_norm]
  exact h

/-- Once JavaScript replaced an exit, that exit may leave, and no other. -/
theorem allows_remember {x : Exit} {k : Stack} (allows : Allows (view none k) x) :
    Allows (view none (remember x k)) x := by
  rw [← allows_norm, view_remember k allows, norm_barrier (a := .closing x) rfl]
  exact (rfl : x = x)

end Cringle.Tracked.Meaning
