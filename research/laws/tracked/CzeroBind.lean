import CzeroMoves
import CzeroPlan
/-! `bind` and `forever` fit. They record nothing of their own. -/
namespace Cringle.Tracked.Meaning

theorem hear_keeps (s : State) (c : Option Err) :
    (s.hear c).mode = s.mode ∧ (s.hear c).stack = s.stack ∧ (s.hear c).fresh = s.fresh ∧
      (s.hear c).noticed = s.noticed ∧ (s.hear c).errors = s.errors := by
  unfold State.hear
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem step_run {s : State} {p : Prog} (mode : s.mode = .run p) (i : Input) :
    step i s = (s.hear i.cancel).begin i.breaks p := by
  unfold step
  rw [mode]

theorem step_pass {s : State} {o : Out} {f : Frame} {k : Stack} (mode : s.mode = .out o)
    (stack : s.stack = f :: k) (i : Input) :
    step i s = { s.hear i.cancel with stack := k }.pass o f := by
  unfold step
  rw [mode]
  simp only [(hear_keeps s i.cancel).2.1, stack]

/-- `reads` hears, stops at the end of the trace, and then does what the program says. -/
theorem reads_opens {n : Nat} {around : List Around} {p : Prog} {page : Page} {m : Read Out}
    (h : reads (n + 1) around p = (hear >>= fun _ => get >>= fun page : Page =>
      if page.left.isEmpty then (throw .cut : Read PUnit) >>= fun _ => m else m)) :
    reads (n + 1) around p page = .error .cut ∨ reads (n + 1) around p page = m (hears page) := by
  rw [h, bind_ok (hear_eq page),
    bind_ok (show (get : Read Page) (hears page) = .ok (hears page, hears page) from rfl)]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- What follows the first part of a `bind`. -/
def follows (n : Nat) (around : List Around) (next : Val → Prog) : Out → Read Out
  | .value v => reads n around (next v)
  | out => pure out

theorem heeds_follows (n : Nat) (around : List Around) (next : Val → Prog) (out : Out) :
    Heeds (follows (n + 1) around next out) := by
  cases out
  · exact heeds_reads _ _ _
  · exact heeds_pure _
  · exact heeds_pure _

theorem reads_reaches {n m : Nat} (le : n ≤ m) {around : List Around} {p : Prog} {page : Page}
    {s : State} {is : List Input} {k : Stack} (h : Reaches (reads n around p) page s is k around) :
    reads m around p page = reads n around p page := by
  refine reads_more le fun bad => ?_
  rcases h with h | ⟨_, _, _, _, _, h, _⟩
  · rw [bad] at h; exact h
  · rw [bad] at h; cases h

/-- A piece, and then what a frame `next` makes of it. -/
theorem follows_reaches {most : Nat} (ih : Pieces most) {first : Prog} {next : Val → Prog}
    {around : List Around} {page : Page} {s : State} {is : List Input} {k : Stack}
    (short : is.length ≤ most) (mode : s.mode = .run first)
    (fits : Fits page s is (.next next :: k) around) :
    ∃ n, Reaches (reads (n + 1) around first >>= follows (n + 1) around next)
      page s is k around := by
  obtain ⟨n, h⟩ := ih first around page s is _ short mode fits
  have same (m : Nat) (le : n ≤ m) := reads_reaches le h
  rcases h with h | ⟨out, page', s', is', k', read, lands⟩
  · exact ⟨n, .inl (stops_bind (by rw [same _ (Nat.le_succ n)]; exact h)
      (heeds_follows n around next))⟩
  have read' (m : Nat) (le : n ≤ m) := (same m le).trans read
  obtain ⟨below, rfl, grown⟩ := grows_passed rfl (fun _ _ _ h => by cases h) lands.grows
  cases is' with
  | nil =>
    refine ⟨n, .inl ?_⟩
    rw [bind_ok (read' _ (Nat.le_succ n))]
    exact heeds_follows n around next out page' lands.fits.over
  | cons i rest =>
    obtain ⟨used, rfl, state⟩ := lands.used
    have stack : s'.stack = .next next :: fill page'.owed below := lands.fits.stack
    have moved := step_pass lands.mode stack i
    obtain ⟨_, _, fresh, noticed, errors⟩ := hear_keeps s' i.cancel
    have onward : Onward page s (used ++ i :: rest) k page' (step i s') rest below :=
      ⟨⟨used ++ [i], by simp, by rw [state, after_append]; rfl⟩, grown⟩
    have near := lands.fits.around
    have short' : rest.length ≤ most := by
      simp only [List.length_append, List.length_cons] at short
      omega
    cases out with
    | value v =>
      have fits' : Fits page' (step i s') rest below around := by
        refine lands.fits.silent ?_ ?_ ?_ ?_ ?_ ?_ near <;> rw [moved] <;>
          first | rfl | assumption
      obtain ⟨m, h'⟩ := ih (next v) around page' _ rest below short' (by rw [moved]; rfl) fits'
      refine ⟨max n m, ?_⟩
      have read'' := reads_reaches (Nat.le_succ_of_le (Nat.le_max_right n m)) h'
      unfold Reaches
      rw [bind_ok (read' _ (Nat.le_succ_of_le (Nat.le_max_left n m)))]
      unfold follows
      dsimp only
      rw [read'']
      rcases h' with h' | ⟨o, p, t, js, j, r, l⟩
      · exact .inl h'
      · exact .inr ⟨o, p, t, js, j, r, onward.lands l⟩
    | thrown no e =>
      refine ⟨n, .inr ⟨.thrown no e, page', step i s', rest, below, ?_, onward.lands ?_⟩⟩
      · rw [bind_ok (read' _ (Nat.le_succ n))]; rfl
      · refine ⟨⟨[], rfl, rfl⟩, by rw [moved]; rfl, ?_, .same, lands.allows⟩
        refine lands.fits.silent ?_ ?_ ?_ ?_ ?_ ?_ near <;> rw [moved] <;>
          first | rfl | assumption
    | leave x =>
      refine ⟨n, .inr ⟨.leave x, page', step i s', rest, below, ?_, onward.lands ?_⟩⟩
      · rw [bind_ok (read' _ (Nat.le_succ n))]; rfl
      · refine ⟨⟨[], rfl, rfl⟩, by rw [moved]; rfl, ?_, .same, lands.allows⟩
        refine lands.fits.silent ?_ ?_ ?_ ?_ ?_ ?_ near <;> rw [moved] <;>
          first | rfl | assumption

/-- A program whose first step only puts a frame `next` on the stack. -/
theorem next_follows {p first : Prog} {next : Val → Prog}
    (begins : ∀ (s : State) b, s.begin b p = s.push (.next next) first)
    (reading : ∀ n around, reads (n + 1) around p = (hear >>= fun _ => get >>= fun page : Page =>
      if page.left.isEmpty then
        (throw .cut : Read PUnit) >>= fun _ => (here around >>= fun _ =>
          (reads n around first >>= follows n around next))
      else (here around >>= fun _ => (reads n around first >>= follows n around next)))) :
    Next p := by
  intro most ih around page s is k short mode fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around p page fits.over)⟩
  | cons i rest =>
    have moved := (step_run mode i).trans (begins _ _)
    obtain ⟨_, stack, fresh, noticed, errors⟩ := hear_keeps s i.cancel
    have fits' : Fits (hears page) (step i s) rest (.next next :: k) around := by
      refine fits.hears.silent ?_ ?_ ?_ ?_ ?_ ?_ fits.hears.around <;> rw [moved] <;>
        first
        | rfl
        | assumption
        | exact congrArg _ (stack.trans fits.hears.stack)
    obtain ⟨n, h⟩ := follows_reaches ih (by simpa using short) (by rw [moved]; rfl) fits'
    refine ⟨n + 2, ?_⟩
    unfold Reaches
    rcases reads_opens (page := page) (reading (n + 1) around) with cut | same
    · exact .inl (by rw [cut]; trivial)
    · rw [same, bind_ok (here_eq around _)]
      rcases h with h | ⟨o, p, t, js, j, r, l⟩
      · exact .inl h
      · refine .inr ⟨o, p, t, js, j, r, Onward.lands ⟨⟨[i], rfl, rfl⟩, ?_⟩ l⟩
        rw [hears_other page]
        exact .same

theorem bindFits : BindFits := fun first next =>
  next_follows (first := first) (next := next) (fun _ _ => rfl) fun n around => by
    rw [reads]
    rfl

theorem foreverFits : ForeverFits := fun p =>
  next_follows (first := p) (next := fun _ => .forever p) (fun _ _ => rfl) fun n around => by
    rw [reads]
    rfl

end Cringle.Tracked.Meaning
