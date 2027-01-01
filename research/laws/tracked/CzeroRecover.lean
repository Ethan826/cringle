import CzeroUnder
/-! `recover` fits. -/
namespace Cringle.Tracked.Meaning

/-- The reader after the exit has closed the program of the recovery. -/
def resumes (n : Nat) (around now : List Around) (reason : Stop) (next : Stop → Prog) :
    Pick → Option Exit → Read Out
  | .throws e, _ => throws e .code >>= endBlock around
  | _, some x => refuse x .endedEarly
  | _, none => look around (.value 0) >>= fun
    | .value _ => enter .replacement >>= fun id => part (reads n now (next reason)) >>= fun out =>
      event (.left id .replacement .finished) >>= fun _ => pure out
    | out => pure out

/-- The reader after the program of the recovery. -/
def recovers (n : Nat) (around now : List Around) (selects : Stop → Pick) (next : Stop → Prog)
    (id : Id) : Out → Read Out
  | .leave (.stop s to) =>
    if to = some id then
      event (.closed id) >>= fun _ => resumes n around now s next (selects s) (forbids now)
    else event (.left id .recovery .finished) >>= fun _ => pure (.leave (.stop s to))
  | out => event (.left id .recovery .finished) >>= fun _ => pure out

theorem heeds_recovers (n : Nat) (around now : List Around) (selects : Stop → Pick)
    (next : Stop → Prog) (id : Id) (out : Out) :
    Heeds (recovers (n + 1) around now selects next id out) := by
  have leaves (o : Out) : Heeds (event (.left id .recovery .finished) >>= fun _ =>
      (pure o : Read Out)) := (heeds_event _).bind fun _ => heeds_pure _
  have calm (s : Stop) (pick : Pick) (shut : Option Exit) :
      Calm (resumes (n + 1) around now s next pick shut) := by
    unfold resumes
    split
    · exact (calm_throws _ _).bind fun _ => calm_endBlock _ _
    · exact calm_refuse _ _
    · refine (calm_look _ _).bind fun o => ?_
      split
      · exact (calm_enter _).bind fun _ => (calm_part (calm_reads _ _ _)).bind fun _ =>
          (calm_event _).bind fun _ => calm_pure _
      · exact calm_pure _
  unfold recovers
  split
  · split
    · intro page h
      rw [event_then]
      exact ((calm_atOnce _).bind fun _ => calm _ _ _) _ h |>.stops
    · exact leaves _
  · exact leaves _

theorem recovers_other {n : Nat} {around now : List Around} {selects : Stop → Pick}
    {next : Stop → Prog} {id : Id} {out : Out}
    (other : ¬ ∃ reason, out = .leave (.stop reason (some id))) :
    recovers n around now selects next id out =
      (event (.left id .recovery .finished) >>= fun _ => pure out) := by
  cases out with
  | value | thrown => rfl
  | leave x =>
    cases x with
    | stop reason to => exact ite_eq_right fun h => other ⟨reason, by rw [h]⟩
    | _ => rfl

theorem recovers_own {n : Nat} {around now : List Around} {selects : Stop → Pick}
    {next : Stop → Prog} {id : Id} {reason : Stop} :
    recovers n around now selects next id (.leave (.stop reason (some id))) =
      (event (.closed id) >>= fun _ =>
        resumes n around now reason next (selects reason) (forbids now)) := by
  unfold recovers
  exact ite_eq_left rfl

theorem pass_recover_other {selects : Stop → Pick} {next : Stop → Prog} {id : Id} {out : Out}
    (other : ¬ ∃ reason, out = .leave (.stop reason (some id))) (t : State) :
    t.pass out (.recover id selects next) =
      ({ t with mode := .out out } : State).emit [.left id .recovery .finished] := by
  cases out with
  | value | thrown => rfl
  | leave x =>
    cases x with
    | stop reason to => exact ite_eq_right fun h => other ⟨reason, by rw [h]⟩
    | _ => rfl

theorem recovered_throws (t : State) (id : Id) (reason : Stop) (e : Err) (next : Stop → Prog) :
    t.recovered id reason (.throws e) next =
      ((t.emit [.closed id]).throw e .code).endBlock (.thrown (t.emit [.closed id]).fresh e) := rfl

theorem recovered_refused {t : State} {id : Id} {reason : Stop} {pick : Pick}
    {next : Stop → Prog} {x : Exit} (no : ∀ e, pick ≠ .throws e)
    (shut : seek (fun _ => false) false none t.stack = .refused x) :
    t.recovered id reason pick next = (t.emit [.closed id]).endEarly x := by
  unfold State.recovered
  have shut' : seek (fun _ => false) false none (t.emit [.closed id]).stack = .refused x := shut
  dsimp only
  rw [shut']
  cases pick <;> first | rfl | exact absurd rfl (no _)

theorem recovered_open {t : State} {id : Id} {reason : Stop} {pick : Pick}
    {next : Stop → Prog} (no : ∀ e, pick ≠ .throws e)
    (free : ∀ x, seek (fun _ => false) false none t.stack ≠ .refused x) :
    t.recovered id reason pick next =
      if t.aborted.isSome && isFree t.stack then (t.emit [.closed id]).look (.value 0)
      else (t.emit [.closed id]).enter .replacement .replacement (next reason) := by
  obtain ⟨_, stack, _, aborted, _, _, _⟩ := t
  unfold State.recovered State.emit
  dsimp only at free ⊢
  generalize seek (fun _ => false) false none stack = sought at free ⊢
  generalize isFree stack = open_
  cases pick <;> first | exact absurd rfl (no _) | skip
  all_goals cases sought <;> first | exact absurd rfl (free _) | skip
  all_goals cases aborted <;> cases open_ <;> rfl

theorem pre_thrown (t : State) (e : Err) (by_ : By) (o : Out) :
    t.trace <+: ((t.throw e by_).endBlock o).trace :=
  (show t.trace <+: (t.throw e by_).trace from ⟨_, rfl⟩).trans (pre_endBlock _ _)

theorem pre_recovered (t : State) (id : Id) (reason : Stop) (pick : Pick) (next : Stop → Prog) :
    (t.emit [.closed id]).trace <+: (t.recovered id reason pick next).trace := by
  unfold State.recovered
  dsimp only
  split
  · exact pre_thrown _ _ _ _
  · exact pre_of_grows (((t.emit [.closed id]).quiet_endEarly _).grows.imp fun _ h => h.1)
  · exact pre_look _ _
  · exact ⟨_, rfl⟩

/-- A look at a place without a cancellation, and one that sees it. -/
theorem looks_value (canceled : Option Err) (open_ : Bool) :
    ((canceled.isSome && open_) = false ∧ looks canceled open_ (.value 0) = pure (.value 0)) ∨
    ((canceled.isSome && open_) = true ∧ ∃ x, looks canceled open_ (.value 0) =
      (atOnce .seen >>= fun _ => pure (.leave x))) := by
  cases canceled <;> cases open_ <;> first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr ⟨rfl, _, rfl⟩

theorem Syncs.looked {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}
    (h : Syncs whole page t k around) (o : Out) :
    look around o page = looks t.aborted (isFree t.stack) o page := by
  unfold look
  rw [bind_ok (show (get : Read Page) page = .ok (page, page) from rfl), bind_ok (here_eq _ _),
    h.canceled, h.isOpen]
  rfl

theorem bind_same {α β : Type} {m m' : Read α} {page : Page} {f : α → Read β}
    (h : m page = m' page) : (m >>= f) page = (m' >>= f) page := by
  simp only [Bind.bind, StateT.bind, h]

theorem bind_leave {m : Read Unit} {page q : Page} {o : Out} {f : Out → Read Out} {x : Exit}
    (read : (m >>= fun _ => pure (.leave x)) page = .ok (o, q))
    (same : f (.leave x) = pure (.leave x)) :
    ((m >>= fun _ => pure (.leave x)) >>= f) page = .ok (o, q) := by
  rw [bind_assoc]
  simp only [pure_bind, same]
  exact read

/-- The step that ends the program of the recovery, and what follows. -/
theorem Syncs.resumes {most : Nat} (ih : Pieces most) {page : Page} {s2 : State} {j : Input}
    {later : List Input} {k : Stack} {around : List Around} {t : State} {id : Id} {reason : Stop}
    {pick : Pick} {next : Stop → Prog} (short : later.length ≤ most)
    (reached : ∃ p world, s2 = run p world)
    (h : Syncs (after (step j s2) later).trace page (t.emit [.closed id]) k around)
    (moved : step j s2 = t.recovered id reason pick next) :
    ∃ n, ∀ m, n ≤ m → Arrives (Meaning.resumes m around (surrounds page.replaced around) reason
      next pick (Meaning.forbids (surrounds page.replaced around))) page page s2 (j :: later) k
      around := by
  have pre := pre_after (step j s2) later
  have over {m : Read Out} (turn : Turn (after (step j s2) later).trace page k around m
      (step j s2)) : Arrives m page page s2 (j :: later) k around :=
    .inr (turn.reaches ⟨⟨[j], rfl, rfl⟩, .same⟩ reached)
  by_cases no : ∃ e, pick = .throws e
  · obtain ⟨e, rfl⟩ := no
    refine ⟨0, fun m _ => over ?_⟩
    rw [moved, recovered_throws] at pre ⊢
    have := Turn.throwsEnd h (e := e) (by_ := .code)
    rw [moved, recovered_throws] at this
    exact this pre
  have no' : ∀ e, pick ≠ .throws e := fun e h => no ⟨e, h⟩
  cases shut : Meaning.forbids (surrounds page.replaced around) with
  | some x =>
    refine ⟨0, fun m _ => over ?_⟩
    have same := moved.trans (recovered_refused no' (h.refused shut))
    have turn := Turn.refuse h (e := .endedEarly) shut (by rw [same] at pre ⊢; exact pre)
    have reader : Meaning.resumes m around (surrounds page.replaced around) reason next pick
        (some x) = refuse x .endedEarly := by
      cases pick <;> first | rfl | exact absurd rfl (no' _)
    rw [reader]
    rw [same] at turn ⊢
    exact turn
  | none =>
    have open_ := recovered_open (t := t) (id := id) (reason := reason) (next := next) no'
      (h.notRefused shut)
    have looked := h.looked (.value 0)
    have reader (m : Nat) : Meaning.resumes m around (surrounds page.replaced around) reason next
        pick none = Meaning.resumes m around (surrounds page.replaced around) reason next
          .takes none := by
      cases pick <;> first | rfl | exact absurd rfl (no' _)
    rcases looks_value (t.emit [.closed id]).aborted (isFree (t.emit [.closed id]).stack) with
      ⟨cond, same⟩ | ⟨cond, x, same⟩
    · rw [same] at looked
      have enters := (moved.trans open_).trans (ite_eq_right (by
        rw [show (t.aborted.isSome && isFree t.stack) = false from cond]
        exact Bool.false_ne_true))
      obtain ⟨n, go⟩ := ih.block (page0 := page) (s0 := s2) (is0 := j :: later) (k0 := k)
        (fun _ => surrounds page.replaced around)
        (fun _ id out => event (.left id .replacement .finished) >>= fun _ => pure out)
        (fun _ _ _ => (heeds_event _).bind fun _ => heeds_pure _) short reached h enters rfl
        (fun _ => rfl) h.around fun out page1 page2 s3 j' later' _ first ends =>
          ⟨0, fun _ _ => ends.leaves (fun _ => rfl) first h.around (fun _ => by cases out <;> rfl)
            (fun _ h => by cases h) ends.allows⟩
      refine ⟨n, fun m le => .of_eq ?_ (go m le)⟩
      rw [reader]
      exact bind_ok looked
    · refine ⟨0, fun m _ => over ?_⟩
      have sees := (moved.trans open_).trans (ite_eq_left cond)
      have turn := Turn.look h (o := .value 0) (fun _ h => by cases h)
        (by rw [congrArg State.trace sees] at pre; exact pre)
      rw [← sees] at turn
      obtain ⟨o, q, read, rest⟩ := turn
      refine ⟨o, q, ?_, rest⟩
      rw [reader]
      rw [looked, same] at read
      exact (bind_same (looked.trans (congrFun same page))).trans
        (bind_leave (m := atOnce .seen) read rfl)

theorem recoverFits : RecoverFits := by
  intro selects p next
  refine next_block (fun m around now => enter .recovery >>= fun id =>
      part (reads m (.recovery id selects :: now) p) >>= recovers m around now selects next id)
    (fun _ _ => by rw [reads]; rfl) (fun t _ => ⟨_, [], rfl, fun _ h => by cases h⟩) ?_
  intro most ih page page0 s i rest k around short reached rep moved syncs
  have near : norm (surrounds page0.replaced around) = norm (view none k) := rep ▸ syncs.around
  refine ih.block (kind := .recovery) (frame := (.recover · selects next)) (p := p)
    (fun id => .recovery id selects :: surrounds page.replaced around)
    (fun m => recovers m around (surrounds page.replaced around) selects next)
    (fun m => heeds_recovers m _ _ _ _) short reached syncs moved rfl (fun _ => rfl)
    (norm_cons syncs.around _) ?_
  intro out page1 page2 s2 j later short2 first ends
  by_cases own : ∃ reason, out = .leave (.stop reason (some (s.hear i.cancel).fresh))
  · obtain ⟨reason, rfl⟩ := own
    have moved2 := (step_pass ends.mode ends.fits.stack j).trans (ite_eq_left rfl)
    have pre := pre_recovered { s2.hear j.cancel with stack := fill page2.owed k }
      (s.hear i.cancel).fresh reason (selects reason) next
    have loud : Loud (s2.hear j.cancel) (step j s2) := by
      rw [moved2]; exact Loud.of _ (fun _ h => by cases h) pre
    have syncs2 := ends.syncs (around := around) (by rw [first]; exact syncs.around) loud
    obtain ⟨q, r, s3, rep3, _⟩ := syncs2.emit (e := .closed (s.hear i.cancel).fresh) (by
      have all := pre_after (step j s2) later
      rw [moved2] at all ⊢
      exact pre.trans all)
    have same : q.replaced = page.replaced :=
      rep3.trans ((hears_keeps_replaced page2).trans (ends.replaced.trans first))
    obtain ⟨n, go⟩ := s3.resumes ih short2 ends.fits.reached moved2
    refine ⟨n, fun m le => ?_⟩
    have arrives := (go m le).onward (ends.before (page0 := page0) (same.trans rep))
    rw [same] at arrives
    refine .of_eq ?_ arrives
    rw [recovers_own, event_then, bind_ok r]
  · refine ⟨0, fun m _ => .of_eq (by rw [recovers_other own]) (ends.leaves (fun _ => rfl)
      (first.trans rep) near (pass_recover_other own) (fun _ h => by cases h) fun x e => ?_)⟩
    rcases ends.allows x e with ⟨r, rfl⟩ | h
    · exact absurd ⟨r, e⟩ own
    · rwa [rep] at h

end Cringle.Tracked.Meaning
