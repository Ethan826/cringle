import CzeroScope
/-! `ask` fits. The clause runs above the program that asked, under the frame `.clause`. -/
namespace Cringle.Tracked.Meaning

def askWant (key : Nat) : Frame → Bool
  | .handle _ key' _ => key = key'
  | _ => false

theorem askWant_wants (key : Nat) : WantsKey key (askWant key) :=
  ⟨fun _ _ _ => rfl, fun f h => by cases f <;> first | rfl | exact absurd rfl (h _ _ _)⟩

theorem ask_sought (t : State) (key : Nat) (v : Val) : ∃ sought,
    sought = seek (askWant key) false none t.stack ∧
    t.ask key v = match sought with
      | .refused x => t.refuse x
      | .found (.handle id _ clause) _ => (t.emit [.asked id]).push (.clause id) (clause v)
      | _ => t.unanswered := ⟨_, rfl, rfl⟩

theorem loud_ask (t : State) (key : Nat) (v : Val) : Loud t (t.ask key v) := by
  obtain ⟨sought, _, e⟩ := ask_sought t key v
  rw [e]
  split
  · exact loud_refusal t _ .refused
  · exact ⟨_, [], rfl, fun _ h => by cases h⟩
  · exact loud_unanswered t

theorem handlerOf_cleanup {key : Nat} {id : Id} {clause : Val → Prog} {outside : List Around}
    {x : Exit} : ∀ {a : List Around},
    handlerOf key true a = .found (id, clause, outside) → ¬ Allows outside x
  | [], h => by cases h
  | .closing _ :: rest, h => handlerOf_cleanup (a := rest) h
  | .cleanup :: rest, h => handlerOf_cleanup (a := rest) h
  | .scope _ :: rest, h => handlerOf_cleanup (a := rest) h
  | .recovery .. :: rest, h => handlerOf_cleanup (a := rest) h
  | .handler .. :: rest, h => by
    unfold handlerOf at h
    split at h
    · cases h; exact fun h => h
    · exact handlerOf_cleanup (a := rest) h

/-- An exit that may leave the clause may also leave the program that asked. -/
theorem handlerOf_allows {key : Nat} {id : Id} {clause : Val → Prog} {outside : List Around}
    {x : Exit} (leaves : Allows outside x) : ∀ {a : List Around},
    handlerOf key false a = .found (id, clause, outside) → Allows a x
  | [], h => by cases h
  | .closing _ :: _, h => by cases h
  | .cleanup :: rest, h => absurd leaves (handlerOf_cleanup (a := rest) h)
  | .scope _ :: rest, h => handlerOf_allows leaves (a := rest) h
  | .recovery .. :: rest, h => .inr (handlerOf_allows leaves (a := rest) h)
  | .handler .. :: rest, h => by
    unfold handlerOf at h
    split at h
    · cases h; exact leaves
    · exact handlerOf_allows leaves (a := rest) h

theorem handlerOf_forbids {key : Nat} {x : Exit} : ∀ {a : List Around},
    handlerOf key false a = .forbidden x → forbids a = some x
  | [], h => by cases h
  | .closing _ :: _, h => by cases h; rfl
  | .cleanup :: rest, h => by
    have never : ∀ a : List Around, handlerOf key true a ≠ .forbidden x := by
      intro a
      induction a with
      | nil => intro h; cases h
      | cons f a ih =>
        cases f <;> first
          | exact ih
          | (unfold handlerOf; split <;> first | exact ih | (intro h; cases h))
    exact absurd h (never rest)
  | .scope _ :: rest, h => handlerOf_forbids (a := rest) h
  | .recovery .. :: rest, h => handlerOf_forbids (a := rest) h
  | .handler .. :: rest, h => by
    unfold handlerOf at h
    split at h
    · cases h
    · exact handlerOf_forbids (a := rest) h

/-- The end of a clause (rule 8). -/
def askEnds (around : List Around) (id : Id) (out : Out) : Read Out :=
  event (.answered id (why out)) >>= fun _ =>
    match out with
    | .leave _ => pure out
    | _ => look around out

theorem heeds_askEnds (around : List Around) (id : Id) (out : Out) :
    Heeds (askEnds around id out) := by
  intro page h
  unfold askEnds event
  generalize e : hears page = q at h
  have cut : (hear >>= fun _ => atOnce (.answered id (why out))) page = .error .cut := by
    rw [bind_ok (hear_eq page), e]
    obtain ⟨_, _, _, _, _, _, _⟩ := q
    cases h
    rfl
  rw [bind_error cut]
  trivial

/-- What the machine does at the end of a clause. -/
def clauseEnds (t : State) (id : Id) (out : Out) : State :=
  match out with
  | .leave _ => { t with mode := .out out }.emit [.answered id (why out)]
  | _ => (t.emit [.answered id (why out)]).look out

theorem pass_clause (t : State) (id : Id) (out : Out) :
    t.pass out (.clause id) = clauseEnds t id out := by cases out <;> rfl

theorem pre_clauseEnds (t : State) (id : Id) (out : Out) :
    (t.emit [.answered id (why out)]).trace <+: (clauseEnds t id out).trace := by
  cases out with
  | leave x => exact List.prefix_refl _
  | _ => exact pre_look _ _

theorem Turn.askEnds {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}
    (h : Syncs whole (hears page) t k around) {id : Id} {out : Out}
    (allows : ∀ x, out = .leave x → Allows (surrounds page.replaced around) x)
    (pre : (clauseEnds t id out).trace <+: whole) :
    Turn whole page k around (askEnds around id out) (clauseEnds t id out) := by
  obtain ⟨q, read, s, rep, _⟩ := h.emit ((pre_clauseEnds t id out).trans pre)
  have rep := rep.trans (replaced_hears_host page)
  refine Turn.before_host (show event _ page = .ok ((), q) from
    (bind_ok (hear_eq page)).trans read) rep ?_
  cases out with
  | leave x => exact s.stays (rep ▸ allows)
  | value v => exact Turn.look s (fun _ e => by cases e) pre
  | thrown no e => exact Turn.look s (fun _ e => by cases e) pre

/-- The body of `ask`. -/
def askBody (n : Nat) (v : Val) (around : List Around) :
    Found (Id × (Val → Prog) × List Around) → Read Out
  | .forbidden x => refuse x .refused
  | .nobody => unanswered around
  | .found (id, clause, outside) => atOnce (.asked id) >>= fun _ =>
    part (reads n outside (clause v)) >>= askEnds around id

theorem askBody_found (n : Nat) (v : Val) (around : List Around) (id : Id) (clause : Val → Prog)
    (outside : List Around) : askBody n v around (.found (id, clause, outside)) =
      (atOnce (.asked id) >>= fun _ =>
        part (reads n outside (clause v)) >>= askEnds around id) := rfl

theorem askFits : AskFits := by
  intro key v most ih around page s is k short mode fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around _ page fits.over)⟩
  | cons i rest =>
    have moved : step i s = (s.hear i.cancel).ask key v := step_run mode i
    have loud : Loud (s.hear i.cancel) (step i s) := moved ▸ loud_ask _ key v
    have syncs := fits.begins loud
    have pre := pre_after (step i s) rest
    have told (t : State) (e : step i s = t) :
        t.trace <+: (after (step i s) rest).trace := congrArg State.trace e ▸ pre
    have once : (namesIn (s.hear i.cancel).stack).Nodup := by
      obtain ⟨q, world, e⟩ := fits.reached
      exact ((State.same_hear s i.cancel).numbered (e ▸ distinct_run q world)).once
    have same := syncs.handler (askWant_wants key) once
    obtain ⟨sought, e, m⟩ := ask_sought (s.hear i.cancel) key v
    rw [← e] at same
    have moved := moved.trans m
    have read (n : Nat) := reads_loud (n := n) (p := .ask key v)
      (body := fun now => askBody n v around (handlerOf key false now))
      (by rw [reads]; rfl) syncs loud pre
    have one : Onward page s (i :: rest) k (hears page) (step i s) rest k :=
      ⟨⟨[i], rfl, rfl⟩, by rw [replaced_hears_host]; exact .same⟩
    have over (turn : Turn (after (step i s) rest).trace (hears page) k around
        (askBody 0 v around (handlerOf key false (surrounds (hears page).replaced around)))
        (step i s)) :
        ∃ fuel, Reaches (reads fuel around (.ask key v)) page s (i :: rest) k around := by
      obtain ⟨o, q, u, js, j, r, lands⟩ := turn.reaches one fits.reached
      exact ⟨1, .inr ⟨o, q, u, js, j, (read 0).trans r, lands⟩⟩
    cases a : handlerOf key false (surrounds (hears page).replaced around) with
    | forbidden x =>
      rw [a] at same over
      rcases sought with ⟨f, _⟩ | _ | _
      · cases f <;> exact False.elim same
      · cases same
        exact over ((congrArg (Turn _ _ _ _ _) moved).mpr
          (Turn.refuse syncs (handlerOf_forbids a) (told _ moved)))
      · exact False.elim same
    | nobody =>
      rw [a] at same over
      rcases sought with ⟨f, _⟩ | _ | _
      · cases f <;> exact False.elim same
      · exact False.elim same
      · exact over ((congrArg (Turn _ _ _ _ _) moved).mpr
          (Turn.unanswered syncs (told _ moved)))
    | found answer =>
      obtain ⟨id, clause, outside⟩ := answer
      rw [a] at same
      rcases sought with ⟨f, _⟩ | _ | _
      · cases f <;> first | exact False.elim same | skip
        obtain ⟨rfl, rfl, _, near⟩ := same
        -- The clause starts.
        rename_i id _ clause _
        have moved : step i s = ((s.hear i.cancel).emit [.asked id]).push (.clause id)
          (clause v) := moved
        have first := told _ moved
        obtain ⟨page1, entered, syncs1, rep, _⟩ := syncs.emit (e := .asked id) first
        have near : norm outside = norm (view none (.clause id :: k)) := by
          rw [syncs.stack] at near
          exact near.trans (congrArg norm (view_fill _ k (some id)))
        have fits1 : Fits { page1 with replaced := none } (step i s) rest (.clause id :: k)
            outside := by
          refine Syncs.fits (syncs1.restack none ?_ ?_ ?_ ?_ ?_ ?_ near) fits.reached <;>
            rw [moved] <;> first
              | rfl
              | exact congrArg (Frame.clause id :: ·) syncs1.stack
        obtain ⟨n, runs⟩ := ih.part (by simpa using short) (by rw [moved]; rfl)
          (fun _ => rfl) fits1
        refine ⟨n + 1, ?_⟩
        unfold Reaches
        rw [read n, a]
        rw [askBody_found, bind_ok entered]
        rcases runs n (Nat.le_refl n) with stops | ⟨out, page2, s2, is2, read2, ends⟩
        · exact .inl (stops_bind stops (heeds_askEnds around id))
        rw [bind_ok read2]
        cases is2 with
        | nil => exact .inl (heeds_askEnds around id out page2 (by
            have := ends.fits.over
            rw [hears_replaced] at this
            exact this))
        | cons j later =>
          -- The clause is over, and the runner looks.
          right
          have moved2 := (step_pass ends.mode ends.fits.stack j).trans (pass_clause _ id out)
          have loud2 : Loud (s2.hear j.cancel) (step j s2) := by
            rw [moved2]
            exact .of (.answered id (why out)) (fun _ h => by cases h)
              (pre_clauseEnds { s2.hear j.cancel with stack := fill page2.owed k } id out)
          have around2 : surrounds page1.replaced around =
              surrounds (hears page).replaced around := by rw [rep]
          have syncs2 := ends.syncs (around := around) (by rw [around2]; exact syncs.around) loud2
          refine Turn.reaches ?_ (ends.onward (q := page2) ?_ rfl) ends.fits.reached
          · refine (congrArg (Turn _ _ _ _ _) moved2).mpr
              (Turn.askEnds syncs2 (fun x e => ?_) ?_)
            case refine_2 => exact congrArg State.trace moved2 ▸ pre_after (step j s2) later
            rw [ends.replaced, around2]
            exact handlerOf_allows (ends.allows x e) a
          · rw [rep, replaced_hears_host]
      · exact False.elim same
      · exact False.elim same


end Cringle.Tracked.Meaning
