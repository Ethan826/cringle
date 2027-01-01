import CzeroUnder
/-! Cleanup of `ensuring` and `scoped`: the pieces of it, one after the other. -/
namespace Cringle.Tracked.Meaning

/-! ## Errors that the library notes together -/

theorem notice_errors (u : State) (es : List (Nat × Err)) (no : Nat) :
    ({ u with errors := es } : State).notice no = { u.notice no with errors := es } := by
  unfold State.notice
  by_cases c : u.noticed.contains no = true
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c]
    rfl

theorem notices_errors (more : List (Nat × Err)) : ∀ (u : State) (es : List (Nat × Err)),
    more.foldl (fun s e => s.notice e.1) { u with errors := es } =
      { more.foldl (fun s e => s.notice e.1) u with errors := es } := by
  induction more with
  | nil => exact fun _ _ => rfl
  | cons a more ih =>
    intro u es
    simp only [List.foldl_cons]
    rw [notice_errors, ih]

theorem notices_keep (more : List (Nat × Err)) : ∀ u : State,
    (more.foldl (fun s e => s.notice e.1) u).errors = u.errors := by
  induction more with
  | nil => exact fun _ => rfl
  | cons a more ih => exact fun u => (ih _).trans (state_notice u a.1).2.2.2.2.2

theorem note_folds (t : State) (es : List (Nat × Err)) :
    ∃ errors, t.note es =
        { es.foldl (fun s e => s.notice e.1) t with errors := errors } ∧
      ((es.foldl (fun s e => s.notice e.1) t).errors ++ es).Perm errors :=
  ⟨(t.note es).errors, rfl, (List.mergeSort_perm _ _).symm⟩

/-- To note errors together is to note them one by one, up to their order. -/
theorem note_cons (t : State) (a : Nat × Err) (es : List (Nat × Err)) :
    ∃ errors, (t.note (a :: es)) = { (t.note [a]).note es with errors := errors } ∧
      ((t.note [a]).note es).errors.Perm errors := by
  obtain ⟨one, first, perm1⟩ := note_folds t [a]
  obtain ⟨two, later, perm2⟩ := note_folds (t.note [a]) es
  obtain ⟨all, whole, perm⟩ := note_folds t (a :: es)
  have both : es.foldl (fun s e => s.notice e.1) (t.note [a]) =
      { es.foldl (fun s e => s.notice e.1) (t.notice a.1) with errors := one } := by
    rw [first]
    exact notices_errors es (t.notice a.1) one
  rw [both] at later perm2
  have perm1 : ((t.notice a.1).errors ++ [a]).Perm one := perm1
  have perm2 : (one ++ es).Perm two := perm2
  have perm : ((es.foldl (fun s e => s.notice e.1) (t.notice a.1)).errors ++ a :: es).Perm
    all := perm
  rw [notices_keep] at perm
  refine ⟨all, ?_, ?_⟩
  · rw [later, whole]
    rfl
  · rw [later]
    have joined := perm1.append_right es
    rw [List.append_assoc] at joined
    exact perm2.symm.trans (joined.symm.trans perm)

/-- The reader's loop over the errors of the cleanup. -/
def notesAll : List (Nat × Err) → Read Unit
  | [] => pure ()
  | a :: es => note a.1 a.2 >>= fun _ => notesAll es

theorem loop_notes {β : Type} (m : Read β) (es : List (Nat × Err)) :
    (do for (no, e) in es do note no e
        m) = (notesAll es >>= fun _ => m) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    unfold notesAll
    rw [bind_assoc, ← ih]
    simp only [List.forIn_cons, bind_assoc, pure_bind]

theorem calm_notesAll : ∀ es, Calm (notesAll es)
  | [] => calm_pure _
  | _ :: es => (calm_note _ _).bind fun _ => calm_notesAll es

theorem Syncs.notes {whole : Trace} {k : Stack} {around : List Around} :
    ∀ (es : List (Nat × Err)) {page : Page} {t : State}, Syncs whole page t k around →
      (t.note es).trace <+: whole →
      ∃ page', notesAll es page = .ok ((), page') ∧ Syncs whole page' (t.note es) k around ∧
        page'.replaced = page.replaced
  | [], page, t, h, _ => ⟨page, rfl, ⟨h.left, h.fresh, h.canceled, h.noticed,
      h.errors.trans (by
        refine .trans ?_ (List.mergeSort_perm _ _).symm
        simp), h.stack, h.owed, h.around⟩, rfl⟩
  | a :: es, page, t, h, pre => by
    obtain ⟨errors, same, perm⟩ := note_cons t a es
    rw [same] at pre ⊢
    have pre' : ((t.note [a]).note es).trace <+: whole := pre
    obtain ⟨q, r, s, rep, _⟩ := h.note (no := a.1) (e := a.2) ((pre_note _ _).trans pre')
    obtain ⟨q', r', s', rep'⟩ := Syncs.notes es s pre'
    exact ⟨q', by unfold notesAll; rw [bind_ok r]; exact r', ⟨s'.left, s'.fresh, s'.canceled,
      s'.noticed, s'.errors.trans perm, s'.stack, s'.owed, s'.around⟩, rep'.trans rep⟩

/-! ## The end of the block -/

theorem ends_errors (around : List Around) (v : Val) (a : Nat × Err) (es : List (Nat × Err)) :
    ends around (.value v) (a :: es) = (get >>= fun page => here around >>= fun now =>
      if page.canceled.isSome && isOpen now then
        notesAll (a :: es) >>= fun _ => look around (.value v)
      else throws (.cleanup v ((a :: es).map (·.1))) .library >>= endBlock around) := by
  rw [← loop_notes]
  rfl

theorem calm_ends (around : List Around) (out : Out) (errors : List (Nat × Err)) :
    Calm (ends around out errors) := by
  cases out <;> cases errors <;> first
    | exact calm_endBlock _ _
    | skip
  rw [ends_errors]
  refine calm_get.bind fun page => (calm_here around).bind fun now => ?_
  split
  · exact (calm_notesAll _).bind fun _ => calm_look _ _
  · exact (calm_throws _ _).bind fun _ => calm_endBlock _ _

theorem Turn.ends {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}
    (h : Syncs whole page t k around) {out : Out} {errors : List (Nat × Err)}
    (allows : ∀ x, out = .leave x → Allows (surrounds page.replaced around) x)
    (pre : (t.finish out errors).trace <+: whole) :
    Turn whole page k around (Meaning.ends around out errors) (t.finish out errors) := by
  cases out <;> cases errors <;> first
    | exact Turn.endBlock h allows pre
    | skip
  rename_i v a es
  unfold Turn
  rw [ends_errors, bind_ok (show (get : Read Page) page = .ok (page, page) from rfl),
    bind_ok (here_eq _ _), h.canceled, h.isOpen]
  have machine : t.finish (.value v) (a :: es) =
      if t.aborted.isSome && isFree t.stack then (t.note (a :: es)).look (.value v)
      else (t.throw (.cleanup v ((a :: es).map (·.1))) .library).endBlock
        (.thrown t.fresh (.cleanup v ((a :: es).map (·.1)))) := rfl
  rw [machine] at pre ⊢
  cases c : t.aborted.isSome && isFree t.stack with
  | true =>
    rw [c] at pre
    have pre' : ((t.note (a :: es)).look (.value v)).trace <+: whole := pre
    obtain ⟨q, r, s, rep⟩ := h.notes (a :: es) ((pre_look _ _).trans pre')
    obtain ⟨o, q', r', mode, s', rep', allows'⟩ :=
      Turn.look s (o := .value v) (fun _ h => by cases h) pre'
    exact ⟨o, q', (bind_ok r).trans r', mode, s', rep'.trans rep, allows'⟩
  | false =>
    rw [c] at pre
    exact Turn.throwsEnd h pre

theorem pre_finish (t : State) (out : Out) (errors : List (Nat × Err)) :
    t.trace <+: (t.finish out errors).trace :=
  pre_of_grows ((t.quiet_finish out errors).grows.imp fun _ h => h.1)

/-! ## The pieces of the cleanup -/

/-- What the reader does once the cleanup is over. -/
def leavesBlock (around : List Around) (id : Id) (kind : Kind) (out : Out)
    (errors : List (Nat × Err)) : Read Out :=
  atOnce (.left id kind .finished) >>= fun _ => ends around out errors

theorem calm_leavesBlock (around : List Around) (id : Id) (kind : Kind) (out : Out)
    (errors : List (Nat × Err)) : Calm (leavesBlock around id kind out errors) :=
  (calm_atOnce _).bind fun _ => calm_ends _ _ _

/-- A piece that releases a resource says so first. -/
def frees (block : Id) : Option Id → Read Unit
  | some r => atOnce (.release r block)
  | none => pure ()

/-- What the reader does after a piece of the cleanup. -/
def tidies (block : Id) (out : Out) (run : Prog → Read Out) (jobs : List (Option Id × Prog))
    (result : Out) : Read (List (Nat × Err)) :=
  hear >>= fun _ => match result, out with
    | .thrown no e, .value _ => notice no >>= fun _ => cleansUp block out run jobs >>=
      fun more => pure ((no, e) :: more)
    | .thrown no e, _ => note no e >>= fun _ => cleansUp block out run jobs
    | _, _ => cleansUp block out run jobs

theorem cleansUp_cons (block : Id) (out : Out) (run : Prog → Read Out) (r : Option Id)
    (c : Prog) (jobs : List (Option Id × Prog)) : cleansUp block out run ((r, c) :: jobs) =
      (frees block r >>= fun _ => part (run c) >>= tidies block out run jobs) := by
  cases r <;> (unfold cleansUp; rfl)

theorem calm_cleansUp {block : Id} {out : Out} {run : Prog → Read Out}
    (calm : ∀ p, Calm (run p)) : ∀ jobs, Calm (cleansUp block out run jobs)
  | [] => calm_pure _
  | (r, c) :: jobs => by
    have ih := calm_cleansUp calm (block := block) (out := out) jobs
    rw [cleansUp_cons]
    refine Calm.bind ?_ fun _ => (calm_part (calm c)).bind fun result => calm_hear.bind fun _ => ?_
    · cases r
      · exact calm_pure _
      · exact calm_atOnce _
    · split
      · exact (calm_notice _).bind fun _ => ih.bind fun _ => calm_pure _
      · exact (calm_note _ _).bind fun _ => ih
      · exact ih

theorem heeds_tidies {block : Id} {out : Out} {run : Prog → Read Out}
    (calm : ∀ p, Calm (run p)) (jobs : List (Option Id × Prog)) (result : Out)
    {f : List (Nat × Err) → Read Out} (after_ : ∀ es, Calm (f es)) :
    Heeds (tidies block out run jobs result >>= f) := by
  have ih := calm_cleansUp calm (block := block) (out := out) jobs
  unfold tidies
  rw [bind_assoc]
  refine Calm.heeds (Calm.bind ?_ after_)
  split
  · exact (calm_notice _).bind fun _ => ih.bind fun _ => calm_pure _
  · exact (calm_note _ _).bind fun _ => ih
  · exact ih

theorem pre_tidy (t : State) (id : Id) (kind : Kind) (jobs : List Job) (out : Out)
    (errors : List (Nat × Err)) : t.trace <+: (t.tidy id kind jobs out errors).trace := by
  cases jobs with
  | nil =>
    have said : t.trace <+: (t.emit [.left id kind .finished]).trace := ⟨_, rfl⟩
    exact said.trans (pre_finish _ _ _)
  | cons job jobs => exact ⟨_, rfl⟩

theorem loud_tidy (t : State) (id : Id) (kind : Kind) {jobs : List Job} (out : Out)
    (errors : List (Nat × Err)) (named : ∀ j ∈ jobs, j.resource.isSome = true) :
    Loud t (t.tidy id kind jobs out errors) := by
  cases jobs with
  | nil => exact Loud.of (.left id kind .finished) (fun _ h => by cases h) (pre_finish _ _ _)
  | cons job jobs =>
    obtain ⟨resource, c⟩ := job
    cases resource with
    | none => exact absurd (named _ (List.mem_cons_self ..)) Bool.false_ne_true
    | some r => exact ⟨.release r id, [], rfl, fun _ h => by cases h⟩

/-- A step that first says that the library caught an error. -/
theorem Loud.noticed {t u v : State} {noticed : List Nat} {no : Nat}
    (first : u.trace = t.trace ++ tells noticed no) (h : Loud u v) : Loud t v := by
  obtain ⟨e, es, told, noise⟩ := h
  unfold tells at first
  rw [first] at told
  split at told
  · exact ⟨e, es, by simpa using told, noise⟩
  · exact ⟨.noticed no, e :: es, by simpa using told, fun _ h => by cases h⟩

theorem Syncs.frees {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}
    (h : Syncs whole page t k around) {id : Id} {r : Option Id}
    (pre : (t.emit (r.toList.map (.release · id))).trace <+: whole) :
    ∃ page', Meaning.frees id r page = .ok ((), page') ∧
      Syncs whole page' (t.emit (r.toList.map (.release · id))) k around ∧
      page'.replaced = page.replaced := by
  cases r with
  | none => exact ⟨page, rfl, ⟨by simpa [State.emit] using h.left, h.fresh, h.canceled, h.noticed,
      h.errors, h.stack, h.owed, h.around⟩, rfl⟩
  | some r =>
    obtain ⟨q, read, s, rep, _⟩ := h.emit (e := .release r id) pre
    exact ⟨q, read, s, rep⟩

/-- The library cleans up a block, piece by piece, and the reader follows. -/
theorem Pieces.tidies {most : Nat} (ih : Pieces most) {id : Id} {kind : Kind} {out : Out}
    {k : Stack} {around : List Around} {page0 : Page} {s0 : State} {is0 : List Input}
    (near : norm (surrounds page0.replaced around) = norm (view none k)) :
    ∀ (jobs : List Job) (errors : List (Nat × Err)) (page : Page) (s : State) (i : Input)
      (rest : List Input) (t : State), (∀ j ∈ jobs.tail, j.resource.isSome = true) →
      (∀ x, out = .leave x → Allows (surrounds page0.replaced around) x) →
      rest.length ≤ most → (∃ p world, s = run p world) → page.replaced = page0.replaced →
      Onward page0 s0 is0 k page (step i s) rest k →
      Syncs (after (step i s) rest).trace page t k around →
      step i s = t.tidy id kind jobs out errors →
      ∃ n, ∀ m, n ≤ m → Arrives (cleansUp id out
        (reads m (.cleanup :: surrounds page0.replaced around))
        (jobs.map fun j => (j.resource, j.run)) >>= fun more =>
          leavesBlock around id kind out (errors ++ more)) page page0 s0 is0 k around := by
  intro jobs
  induction jobs with
  | nil =>
    intro errors page s i rest t _ allows _ reached rep onward syncs moved
    refine ⟨0, fun m _ => .inr (Turn.reaches (page' := page) ?_ onward reached)⟩
    have pre := pre_after (step i s) rest
    have moved' : step i s = (t.emit [.left id kind .finished]).finish out errors := moved
    rw [congrArg State.trace moved'] at pre
    obtain ⟨q, r, s1, rep1, _⟩ := syncs.emit (e := .left id kind .finished)
      ((pre_finish _ _ _).trans pre)
    obtain ⟨o, q', r', mode, s2, rep2, allows'⟩ := Turn.ends s1 (out := out) (errors := errors)
      (by rw [rep1, rep]; exact allows) pre
    rw [← moved'] at mode s2
    refine ⟨o, q', ?_, mode, s2, rep2.trans rep1, allows'⟩
    show (leavesBlock around id kind out (errors ++ [])) page = _
    rw [List.append_nil]
    exact (bind_ok r).trans r'
  | cons job jobs again =>
    intro errors page s i rest t named allows short reached rep onward syncs moved
    have named : ∀ j ∈ jobs, j.resource.isSome = true := named
    have moved' : step i s = (t.emit (job.resource.toList.map (.release · id))).push
      (.cleaning id kind jobs out errors) job.run := moved
    have pre := pre_after (step i s) rest
    rw [congrArg State.trace moved'] at pre
    obtain ⟨q, freed, s1, rep1⟩ := syncs.frees (id := id) (r := job.resource) pre
    have inside : Fits { q with replaced := none } (step i s) rest
        (.cleaning id kind jobs out errors :: k)
        (.cleanup :: surrounds page0.replaced around) := by
      refine Syncs.fits (s1.restack none ?_ ?_ ?_ ?_ ?_ ?_ (norm_cons near _)) reached <;>
        rw [moved'] <;> first
          | rfl
          | exact congrArg _ s1.stack
    obtain ⟨n, go⟩ := ih.under (page0 := page0) (s0 := s0) (is0 := is0) (k0 := k)
      (around := around) short (by rw [moved']; rfl) (fun _ => rfl) inside
      (fun m result => Meaning.tidies id out
        (reads m (.cleanup :: surrounds page0.replaced around))
        (jobs.map fun j => (j.resource, j.run)) result >>= fun more =>
          leavesBlock around id kind out (errors ++ more))
      (fun m result => heeds_tidies (fun _ => calm_reads _ _ _) _ _
        fun _ => calm_leavesBlock _ _ _ _ _) (by
      intro result page2 s2 j later fewer ends
      have moved2 := step_pass ends.mode ends.fits.stack j
      have pre2 := pre_after (step j s2) later
      have rep2 : page2.replaced = page0.replaced := ends.replaced.trans (rep1.trans rep)
      have onward2 (q' : Page) (same : q'.replaced = page0.replaced) :
          Onward page0 s0 is0 k q' (step j s2) later k := by
        obtain ⟨⟨a, e1, e2⟩, _⟩ := onward
        obtain ⟨b, e3, e4⟩ := ends.used
        refine ⟨⟨a ++ (b ++ [j]), by rw [e1, e3]; simp, ?_⟩, by rw [same]; exact .same⟩
        rw [after_append, after_append, ← e2, ← e4]
        rfl
      have syncs2 (loud : Loud (s2.hear j.cancel) (step j s2)) :=
        ends.syncs (around := around) (by rw [rep1, rep]; exact near) loud
      have rep3 := (hears_keeps_replaced page2).trans rep2
      by_cases threw : ∃ no e, result = .thrown no e
      · obtain ⟨no, e, rfl⟩ := threw
        by_cases fine : ∃ v, out = .value v
        · obtain ⟨v, rfl⟩ := fine
          have moved3 : step j s2 = (State.notice { s2.hear j.cancel with
              stack := fill page2.owed k } no).tidy id kind jobs (.value v)
                (errors ++ [(no, e)]) := moved2
          have told := (state_notice { s2.hear j.cancel with stack := fill page2.owed k } no).1
          have h := syncs2 (moved3 ▸ Loud.noticed told (loud_tidy _ _ _ _ _ named))
          rw [congrArg State.trace moved3] at pre2
          obtain ⟨q', r, h', rep', _⟩ := h.notice ((pre_tidy _ _ _ _ _ _).trans pre2)
          obtain ⟨n, go⟩ := again (errors ++ [(no, e)]) q' s2 j later _
            (fun x m => named x (List.mem_of_mem_tail m)) allows fewer ends.fits.reached
            (rep'.trans rep3) (onward2 q' (rep'.trans rep3)) h' moved3
          refine ⟨n, fun m le => .of_eq ?_ (go m le)⟩
          unfold Meaning.tidies
          simp only [bind_assoc, pure_bind]
          rw [bind_ok (hear_eq page2), bind_ok r]
          simp only [List.append_assoc, List.singleton_append]
        · have moved3 : step j s2 = (State.note { s2.hear j.cancel with
              stack := fill page2.owed k } [(no, e)]).tidy id kind jobs out errors := by
            rw [moved2]
            cases out <;> first | rfl | exact absurd ⟨_, rfl⟩ fine
          have told := (state_note { s2.hear j.cancel with stack := fill page2.owed k } no e).1
          have h := syncs2 (moved3 ▸ Loud.noticed told (loud_tidy _ _ _ _ _ named))
          rw [congrArg State.trace moved3] at pre2
          obtain ⟨q', r, h', rep', _⟩ := h.note ((pre_tidy _ _ _ _ _ _).trans pre2)
          obtain ⟨n, go⟩ := again errors q' s2 j later _
            (fun x m => named x (List.mem_of_mem_tail m)) allows fewer ends.fits.reached
            (rep'.trans rep3) (onward2 q' (rep'.trans rep3)) h' moved3
          refine ⟨n, fun m le => .of_eq ?_ (go m le)⟩
          unfold Meaning.tidies
          rw [bind_assoc, bind_ok (hear_eq page2)]
          cases out <;> first
            | exact absurd ⟨_, rfl⟩ fine
            | (dsimp only; rw [bind_assoc, bind_ok r])
      · have moved3 : step j s2 = State.tidy { s2.hear j.cancel with
            stack := fill page2.owed k } id kind jobs out errors := by
          rw [moved2]
          cases result <;> first
            | exact absurd ⟨_, _, rfl⟩ threw
            | (cases out <;> rfl)
        have h := syncs2 (moved3 ▸ loud_tidy { s2.hear j.cancel with
          stack := fill page2.owed k } _ _ _ _ named)
        obtain ⟨n, go⟩ := again errors (hears page2) s2 j later _
          (fun x m => named x (List.mem_of_mem_tail m)) allows fewer ends.fits.reached
          rep3 (onward2 _ rep3) h moved3
        refine ⟨n, fun m le => .of_eq ?_ (go m le)⟩
        unfold Meaning.tidies
        rw [bind_assoc, bind_ok (hear_eq page2)]
        cases result <;> first
          | exact absurd ⟨_, _, rfl⟩ threw
          | (cases out <;> rfl))
    refine ⟨n, fun m le => .of_eq ?_ (go m le)⟩
    rw [List.map_cons, cleansUp_cons, bind_assoc, bind_ok freed, bind_assoc]

end Cringle.Tracked.Meaning
