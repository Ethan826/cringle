import CzeroSteps
/-! `ret`, `code` and `raise` fit. -/
namespace Cringle.Tracked.Meaning

theorem linesFit : LinesFit := by
  refine ⟨fun v => ?_, fun label => ?_, fun e => ?_⟩
  · intro most _ around page s is k _ mode fits
    refine ⟨1, ?_⟩
    cases is with
    | nil => exact .inl (heeds_reads 0 around _ page fits.over)
    | cons i rest =>
      have moved := step_run mode i
      obtain ⟨_, stack, fresh, noticed, errors⟩ := hear_keeps s i.cancel
      have fits' : Fits (hears page) (step i s) rest k around := by
        refine fits.hears.silent ?_ ?_ ?_ ?_ ?_ ?_ fits.hears.around <;> rw [moved] <;>
          first | rfl | assumption | exact stack.trans fits.hears.stack
      unfold Reaches
      rcases reads_opens (n := 0) (around := around) (p := .ret v) (page := page)
        (m := here around >>= fun _ => pure (.value v)) (by rw [reads]) with cut | same
      · exact .inl (by rw [cut]; trivial)
      · rw [same, bind_ok (here_eq _ _)]
        exact .inr ⟨.value v, hears page, step i s, rest, k, rfl, ⟨[i], rfl, rfl⟩,
          by rw [moved]; rfl, fits', by rw [hears_other page]; exact .same, fun _ h => by cases h⟩
  · refine next_turn (fun _ _ => atOnce (.code label) >>= fun _ => pure (.value 0))
      (fun _ => by rw [reads]; rfl) (fun t _ => ⟨_, [], rfl, fun _ h => by cases h⟩) ?_
    intro whole page t k around b syncs pre
    obtain ⟨q, read, syncs', rep, _⟩ := syncs.emit (e := .code label) pre
    exact ⟨.value 0, q, by rw [bind_ok read]; rfl, rfl, syncs'.mode _, rep, fun _ h => by cases h⟩
  · exact next_turn (fun _ _ => throws e .code) (fun _ => by rw [reads]; rfl)
      (fun t _ => ⟨_, [], rfl, fun _ h => by cases h⟩) fun _ _ _ _ _ _ syncs pre =>
        Turn.throws syncs pre

end Cringle.Tracked.Meaning
