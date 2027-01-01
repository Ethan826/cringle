import CzeroSteps
/-! `handle` fits. This is the pattern for every block of the library. -/
namespace Cringle.Tracked.Meaning

theorem handleFits : HandleFits := by
  intro key clause p most ih around page s is k short mode fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around _ page fits.over)⟩
  | cons i rest =>
    -- The first step enters the block.
    have moved := step_run mode i
    have loud : Loud (s.hear i.cancel) (step i s) :=
      moved ▸ ⟨_, [], rfl, fun _ h => by cases h⟩
    have syncs := fits.begins loud
    obtain ⟨page1, entered, rep, _, mode1, fits1⟩ := syncs.enters
      (kind := .handler) (frame := (.handle · key clause)) (p := p)
      (inner := .handler (s.hear i.cancel).fresh key clause ::
        surrounds (hears page).replaced around)
      none fits.reached moved rfl (norm_cons syncs.around _)
    -- The part under it.
    obtain ⟨n, runs⟩ := ih.part (by simpa using short) mode1 (fun _ => rfl) fits1
    refine ⟨n + 1, ?_⟩
    unfold Reaches
    rw [reads_loud (body := fun now => enter .handler >>= fun id =>
      part (reads n (.handler id key clause :: now) p) >>= fun out =>
        event (.left id .handler .finished) >>= fun _ => pure out) (by rw [reads]; rfl)
      syncs loud (pre_after _ _), bind_ok entered]
    have calm (out : Out) : Heeds (event (.left (s.hear i.cancel).fresh .handler .finished) >>=
        fun _ => (pure out : Read Out)) := (heeds_event _).bind fun _ => heeds_pure _
    rcases runs n (Nat.le_refl n) with stops | ⟨out, page2, s2, is2, read, ends⟩
    · exact .inl (stops_bind stops calm)
    rw [bind_ok read]
    cases is2 with
    | nil => exact .inl (calm out page2 (by
        have := ends.fits.over
        rw [hears_replaced] at this
        exact this))
    | cons j later =>
      -- The last step leaves it.
      right
      have moved2 := step_pass ends.mode ends.fits.stack j
      have leaves : step j s2 = ({ s2.hear j.cancel with
          stack := fill page2.owed k, mode := .out out }).emit
            [.left (s.hear i.cancel).fresh .handler .finished] := by
        rw [moved2]; cases out <;> rfl
      have loud2 : Loud (s2.hear j.cancel) (step j s2) :=
        leaves ▸ ⟨_, [], rfl, fun _ h => by cases h⟩
      have syncs2 := ends.syncs (around := around) (by rw [rep]; exact syncs.around) loud2
      refine Turn.reaches ?_ (ends.onward (q := page2) ?_ rfl) ends.fits.reached
      · have last := (syncs2.mode (.out out)).emit (e := .left (s.hear i.cancel).fresh .handler
          .finished) (by rw [← leaves]; exact pre_after _ _)
        obtain ⟨q, r, s3, rep3, _⟩ := last
        have same : q.replaced = page2.replaced := by rw [rep3, hears_other]
        refine ⟨out, q, ?_, by rw [leaves]; rfl, leaves ▸ s3, same, fun x e => ?_⟩
        · unfold event
          rw [bind_ok (show (hear >>= fun _ => atOnce _) page2 = .ok ((), q) from
            (bind_ok (hear_eq page2)).trans r)]
          rfl
        · rw [same, ends.replaced, rep]
          exact ends.allows x e
      · rw [rep, hears_other]

end Cringle.Tracked.Meaning
