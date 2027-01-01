import CzeroLeaves
/-! `tryCatch` fits. It is as `bind`, but the step that catches the error records an event. -/
namespace Cringle.Tracked.Meaning

/-- What follows the body of a `try` with a `catch`. -/
def catching (n : Nat) (around : List Around) (next : Err → Prog) : Out → Read Out
  | .thrown no e => event (.caught no) >>= fun _ => reads n around (next e)
  | out => pure out

theorem heeds_catching (n : Nat) (around : List Around) (next : Err → Prog) (out : Out) :
    Heeds (catching (n + 1) around next out) := by
  cases out
  · exact heeds_pure _
  · exact (heeds_event _).bind fun _ => heeds_reads _ _ _
  · exact heeds_pure _

theorem catching_reaches {most : Nat} (ih : Pieces most) {body : Prog} {next : Err → Prog}
    {around : List Around} {page : Page} {s : State} {is : List Input} {k : Stack}
    (short : is.length ≤ most) (mode : s.mode = .run body)
    (fits : Fits page s is (.tryCatch next :: k) around) :
    ∃ n, Reaches (reads (n + 1) around body >>= catching (n + 1) around next)
      page s is k around := by
  obtain ⟨n, h⟩ := ih body around page s is _ short mode fits
  have same (m : Nat) (le : n ≤ m) := reads_reaches le h
  rcases h with h | ⟨out, page', s', is', k', read, lands⟩
  · exact ⟨n, .inl (stops_bind (by rw [same _ (Nat.le_succ n)]; exact h)
      (heeds_catching n around next))⟩
  have read' (m : Nat) (le : n ≤ m) := (same m le).trans read
  obtain ⟨below, rfl, grown⟩ := grows_passed rfl (fun _ _ _ h => by cases h) lands.grows
  cases is' with
  | nil =>
    refine ⟨n, .inl ?_⟩
    rw [bind_ok (read' _ (Nat.le_succ n))]
    exact heeds_catching n around next out page' lands.fits.over
  | cons i rest =>
    obtain ⟨used, rfl, state⟩ := lands.used
    have stack : s'.stack = .tryCatch next :: fill page'.owed below := lands.fits.stack
    have moved := step_pass lands.mode stack i
    obtain ⟨_, _, fresh, noticed, errors⟩ := hear_keeps s' i.cancel
    have steps : ∃ u, used ++ i :: rest = u ++ rest ∧ step i s' = after s u :=
      ⟨used ++ [i], by simp, by rw [state, after_append]; rfl⟩
    have near := lands.fits.around
    have short' : rest.length ≤ most := by
      simp only [List.length_append, List.length_cons] at short
      omega
    have plain (o : Out) (e : step i s' = { s'.hear i.cancel with
        stack := fill page'.owed below, mode := .out o })
        (allows : ∀ x, o = .leave x → Allows (surrounds page'.replaced around) x) :
        Lands page s (used ++ i :: rest) k around o page' (step i s') rest below := by
      refine ⟨steps, by rw [e], ?_, grown, allows⟩
      refine lands.fits.silent ?_ ?_ ?_ ?_ ?_ ?_ near <;> rw [e] <;> first | rfl | assumption
    cases out with
    | thrown no e =>
      obtain ⟨q, heard, rep, _, fits'⟩ := lands.fits.leaves (around := around)
        page'.replaced moved (fun _ h => by cases h) near
      obtain ⟨m, h'⟩ := ih (next e) around q _ rest below short' (by rw [moved]; rfl) fits'
      refine ⟨max n m, ?_⟩
      have read'' := reads_reaches (Nat.le_succ_of_le (Nat.le_max_right n m)) h'
      unfold Reaches
      rw [bind_ok (read' _ (Nat.le_succ_of_le (Nat.le_max_left n m)))]
      unfold catching
      dsimp only
      rw [bind_ok heard, read'']
      rcases h' with h' | ⟨o, p, t, js, j, r, l⟩
      · exact .inl h'
      · exact .inr ⟨o, p, t, js, j, r, Onward.lands ⟨steps, rep ▸ grown⟩ l⟩
    | value v =>
      exact ⟨n, .inr ⟨_, page', _, rest, below,
        by rw [bind_ok (read' _ (Nat.le_succ n))]; rfl, plain _ moved lands.allows⟩⟩
    | leave x =>
      exact ⟨n, .inr ⟨_, page', _, rest, below,
        by rw [bind_ok (read' _ (Nat.le_succ n))]; rfl, plain _ moved lands.allows⟩⟩

theorem tryCatchFits : TryCatchFits := by
  intro body next most ih around page s is k short mode fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around _ page fits.over)⟩
  | cons i rest =>
    have moved := step_run mode i
    obtain ⟨_, stack, fresh, noticed, errors⟩ := hear_keeps s i.cancel
    have fits' : Fits (hears page) (step i s) rest (.tryCatch next :: k) around := by
      refine fits.hears.silent ?_ ?_ ?_ ?_ ?_ ?_ fits.hears.around <;> rw [moved] <;>
        first
        | rfl
        | assumption
        | exact congrArg _ (stack.trans fits.hears.stack)
    obtain ⟨n, h⟩ := catching_reaches ih (by simpa using short) (by rw [moved]; rfl) fits'
    refine ⟨n + 2, ?_⟩
    unfold Reaches
    rcases reads_opens (n := n + 1) (around := around) (p := .tryCatch body next) (page := page)
      (m := here around >>= fun _ => reads (n + 1) around body >>= catching (n + 1) around next)
      (by rw [reads]; rfl) with cut | same
    · exact .inl (by rw [cut]; trivial)
    · rw [same, bind_ok (here_eq around _)]
      rcases h with h | ⟨o, p, t, js, j, r, l⟩
      · exact .inl h
      · refine .inr ⟨o, p, t, js, j, r, Onward.lands ⟨⟨[i], rfl, rfl⟩, ?_⟩ l⟩
        rw [hears_other page]
        exact .same

end Cringle.Tracked.Meaning

