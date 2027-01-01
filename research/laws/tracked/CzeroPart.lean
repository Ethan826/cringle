import CzeroBind
/-! `part` fits: a block of the library, or the whole run, around a piece. -/
namespace Cringle.Tracked.Meaning

/-- What the machine records when the library catches this error. -/
def tells (noticed : List Nat) (no : Nat) : Trace :=
  if noticed.contains no then [] else [.noticed no]

def catches (noticed : List Nat) (no : Nat) : List Nat :=
  if noticed.contains no then noticed else noticed ++ [no]

theorem notice_eq {page : Page} {no : Nat} {more : Trace}
    (h : page.left = tells page.noticed no ++ more) :
    notice no page = .ok ((), { page with left := more, noticed := catches page.noticed no }) := by
  obtain ⟨_, _, _, _, noticed, _, _⟩ := page
  unfold notice
  rw [bind_ok (show (get : Read Page) _ = .ok (_, _) from rfl)]
  unfold tells at h
  unfold catches
  dsimp only at h ⊢
  by_cases c : noticed.contains no = true
  · rw [ite_eq_left c] at h ⊢
    cases h
    simp only [c]
    rfl
  · rw [ite_eq_right c] at h ⊢
    simp only [c]
    rw [bind_ok (atOnce_eq h)]
    rfl

theorem note_eq {page : Page} {no : Nat} {e : Err} {more : Trace}
    (h : page.left = tells page.noticed no ++ more) :
    note no e page = .ok ((), { page with
      left := more, noticed := catches page.noticed no, errors := page.errors ++ [(no, e)] }) := by
  unfold note
  rw [bind_ok (notice_eq h)]
  rfl

/-- The machine's side of `note`, for one error. -/
theorem state_note (s : State) (no : Nat) (e : Err) :
    (s.note [(no, e)]).trace = s.trace ++ tells s.noticed no ∧
    (s.note [(no, e)]).noticed = catches s.noticed no ∧
    (s.note [(no, e)]).stack = s.stack ∧ (s.note [(no, e)]).fresh = s.fresh ∧
    (s.note [(no, e)]).aborted = s.aborted ∧
    (s.errors ++ [(no, e)]).Perm (s.note [(no, e)]).errors := by
  have sorts (le : Nat × Err → Nat × Err → Bool) :=
    (List.mergeSort_perm (s.errors ++ [(no, e)]) le).symm
  unfold State.note State.notice tells catches
  simp only [List.foldl_cons, List.foldl_nil]
  by_cases c : s.noticed.contains no = true
  · rw [ite_eq_left c, ite_eq_left c, ite_eq_left c]
    exact ⟨(List.append_nil _).symm, rfl, rfl, rfl, rfl, sorts _⟩
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c]
    exact ⟨rfl, rfl, rfl, rfl, rfl, sorts _⟩

/-- What `part` does after the piece. -/
def closes (replaced : Option Exit) (out : Out) : Read Out :=
  match replaced, out with
  | some x, .thrown no e => hear >>= fun _ => note no e >>= fun _ => pure (.leave x)
  | some x, _ => pure (.leave x)
  | none, _ => pure out

theorem modifyGet_eq {α : Type} (f : Page → α × Page) (page : Page) :
    (modifyGet f : Read α) page = .ok ((f page).1, (f page).2) := rfl

theorem part_ok {inside : Read Out} {page q : Page} {out : Out}
    (h : inside { page with replaced := none } = .ok (out, q)) :
    part inside page = closes q.replaced out { q with replaced := page.replaced } := by
  unfold part
  rw [bind_ok (modifyGet_eq _ page), bind_ok h,
    bind_ok (modifyGet_eq _ q)]
  unfold closes
  rfl

theorem part_error {inside : Read Out} {page : Page} {e : Halt}
    (h : inside { page with replaced := none } = .error e) : part inside page = .error e := by
  unfold part
  rw [bind_ok (modifyGet_eq _ page), bind_error h]

theorem heeds_closes (r : Option Exit) (out : Out) : Heeds (closes r out) := by
  unfold closes
  split
  · exact ((calm_note _ _).bind fun _ => calm_pure _).heeds
  · exact heeds_pure _
  · exact heeds_pure _

/-- `hear` looks at neither the errors nor the replaced exit. -/
theorem hears_with (page : Page) (r : Option Exit) (es : List (Nat × Err)) :
    hears { page with errors := es, replaced := r } =
      { hears page with errors := es, replaced := r } := by
  obtain ⟨left, _, canceled, _, _, _, _⟩ := page
  cases canceled <;> cases left <;> first
    | rfl
    | (rename_i e _; cases e <;> rfl)

theorem Fits.noticed {page : Page} {s : State} {is : List Input} {k : Stack}
    {around : List Around} (h : Fits page s is k around) :
    (Meaning.hears page).noticed = s.noticed := by
  rw [h.same, hears_other]
  rfl

theorem hears_replaced (page : Page) (r : Option Exit) :
    hears { page with replaced := r } = { hears page with replaced := r } := by
  obtain ⟨left, _, canceled, _, _, _, _⟩ := page
  cases canceled <;> cases left <;> first
    | rfl
    | (rename_i e _; cases e <;> rfl)

theorem partFits : PartFits := by
  intro inside inner page s is k shuts near h
  rcases h with h | ⟨out, q, s', is', k', read, lands⟩
  · left
    cases r : inside { page with replaced := none } with
    | error e => rw [part_error r]; rw [r] at h; exact h
    | ok x =>
      rw [part_ok r]
      rw [r] at h
      exact heeds_closes _ _ _ (by rw [hears_replaced]; exact h)
  rw [part_ok read]
  rcases grows_shut shuts lands.grows rfl with ⟨none_, rfl⟩ | ⟨x, some_, rfl, allows⟩
  · refine .inr ⟨out, { q with replaced := page.replaced }, s', is', by rw [none_]; rfl, rfl, ?_⟩
    have : ({ q with replaced := none } : Page) = q := by rw [← none_]
    dsimp only
    rw [this]
    exact lands
  cases is' with
  | nil => exact .inl (heeds_closes _ _ _ (by rw [hears_replaced]; exact lands.fits.over))
  | cons i rest =>
    right
    have stack : s'.stack = .closer x :: fill q.owed k := lands.fits.stack
    have moved := step_pass lands.mode stack i
    obtain ⟨_, _, fresh, noticed, errors⟩ := hear_keeps s' i.cancel
    obtain ⟨used, rfl, state⟩ := lands.used
    have used' : ∃ u, used ++ i :: rest = u ++ rest ∧ step i s' = after s u :=
      ⟨used ++ [i], by simp, by rw [state, after_append]; rfl⟩
    have allowed : Allows inner x := by rw [← allows_norm, near, allows_norm]; exact allows
    have plain (o : Out) (h : step i s' = { s'.hear i.cancel with
        stack := fill q.owed k, mode := .out (.leave x) })
        (r : closes q.replaced o = pure (.leave x)) :
        ∃ out page' s'' is'', closes q.replaced o { q with replaced := page.replaced } =
          .ok (out, page') ∧ page'.replaced = page.replaced ∧
          Lands { page with replaced := none } s (used ++ i :: rest) k inner out
            { page' with replaced := none } s'' is'' k := by
      refine ⟨.leave x, { q with replaced := page.replaced }, step i s', rest, by rw [r]; rfl, rfl,
        used', by rw [h], ?_, .same, fun y e => by cases e; exact allowed⟩
      refine ⟨?_, ?_, by rw [h], ?_, near, reached_after lands.fits.reached [i]⟩
      · have := hears_silent lands.fits.same (by rw [h]) (by rw [h]) (by rw [h]; exact fresh)
          (by rw [h]; exact noticed)
        dsimp only
        rw [hears_replaced, this]
        exact (hears_replaced _ _).symm
      · rw [h]; exact errors ▸ lands.fits.errors
      · rw [h]; exact fresh ▸ lands.fits.owed
    cases out with
    | value v => exact plain _ moved (by rw [some_]; rfl)
    | leave y => exact plain _ moved (by rw [some_]; rfl)
    | thrown no e =>
      obtain ⟨trace, caught, stack', fresh', aborted, perm⟩ :=
        state_note { s'.hear i.cancel with stack := fill q.owed k } no e
      have moved' : step i s' =
          ({ s'.hear i.cancel with stack := fill q.owed k }.note [(no, e)]).leave x := moved
      have told : (step i s').trace = (s'.hear i.cancel).trace ++ tells s'.noticed no := by
        rw [moved']; rw [noticed] at trace; exact trace
      have listed : (q.errors ++ [(no, e)]).Perm (step i s').errors := by
        rw [moved']
        exact ((errors ▸ lands.fits.errors).append_right _).trans perm
      have owes : ∀ o ∈ q.owed, o.1 < (step i s').fresh := by
        rw [moved']; exact (fresh'.trans fresh) ▸ lands.fits.owed
      have shape : (step i s').stack = fill q.owed k := by rw [moved']; exact stack'
      have caught' : (step i s').noticed = catches s'.noticed no := by
        rw [moved']; rw [noticed] at caught; exact caught
      rw [some_]
      unfold closes
      dsimp only
      rw [bind_ok (hear_eq _), hears_replaced]
      by_cases c : s'.noticed.contains no = true
      · have quiet : tells s'.noticed no = [] := by unfold tells; rw [ite_eq_left c]
        have still : catches s'.noticed no = s'.noticed := by unfold catches; rw [ite_eq_left c]
        have same := hears_silent lands.fits.same (by rw [told, quiet, List.append_nil])
          (by rw [moved']; exact aborted) (by rw [moved']; exact fresh'.trans fresh)
          (caught'.trans still)
        rw [bind_ok (note_eq (more := (hears q).left) (by
          dsimp only; rw [lands.fits.noticed, quiet]; rfl))]
        refine ⟨.leave x, _, step i s', rest, rfl, rfl, used', by rw [moved']; rfl,
          ⟨?_, ?_, ?_, ?_, near, reached_after lands.fits.reached [i]⟩, .same,
          fun y e => by cases e; exact allowed⟩
        · have back : (catches (hears q).noticed no) = (hears q).noticed := by
            rw [lands.fits.noticed, still]
          have errs : (hears q).errors = q.errors := by rw [hears_other]
          have owed_ : (hears q).owed = q.owed := by rw [hears_other]
          dsimp only
          rw [back, errs]
          have one := hears_with (hears q) none (q.errors ++ [(no, e)])
          rw [hears_hears] at one
          have two := hears_with (pageOf (step i s') rest q) none (q.errors ++ [(no, e)])
          rw [← same] at two
          refine one.trans (two.symm.trans (congrArg hears ?_))
          unfold pageOf
          dsimp only
          rw [owed_]
        · rw [hears_other q]; exact listed
        · rw [hears_other q]; exact shape
        · rw [hears_other q]; exact owes
      · have loud : tells s'.noticed no = [.noticed no] := by unfold tells; rw [ite_eq_right c]
        rw [loud] at told
        have heard := hears_event lands.fits.same told fun _ h => by cases h
        rw [heard, bind_ok (note_eq (more := ahead (step i s') rest) (by rw [loud]))]
        refine ⟨.leave x, _, step i s', rest, rfl, rfl, used', by rw [moved']; rfl,
          ⟨?_, listed, shape, owes, near, reached_after lands.fits.reached [i]⟩, .same,
          fun y e => by cases e; exact allowed⟩
        unfold pageOf
        dsimp only
        rw [caught', show (step i s').fresh = s'.fresh by rw [moved']; exact fresh'.trans fresh,
          show (step i s').aborted = (s'.hear i.cancel).aborted by rw [moved']; exact aborted]

end Cringle.Tracked.Meaning
