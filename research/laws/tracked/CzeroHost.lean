import BlockNumbers
import CzeroStop
/-! `host` fits. CzeroScope.lean uses the same lemmas for the step that `acquire` starts. A step of
the host may wait for its answer, so the proof goes by induction on the inputs that the machine
waits for. -/
namespace Cringle.Tracked.Meaning

theorem take_eq {page : Page} {e : Event} {es : Trace} (h : page.left = e :: es) :
    take page = .ok (e, { page with left := es }) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := page
  cases h
  rfl

/-- What the reader does once it has read the answer's first event. -/
def hostFail (around now : List Around) (e : Err) : Read Out := do
  match (← get).canceled with
  | some reason =>
    if isOpen now && isAbort e reason then look around (.value 0)
    else look around (← throws e .host)
  | none => throws e .host

/-- The answer of the host, as `host` reads it. -/
def hostEnd (around now : List Around) (opens : Option (Id × (Val → Prog))) (step : Id) :
    Read Out := do
  match ← take with
  | .ended step' (.ok v) =>
    unless step' = step do throw .wrong
    if let some (scope, release) := opens then
      atOnce (.owned step scope)
      modify fun page => { page with owed := (scope, step, release v) :: page.owed }
    look around (.value v)
  | .ended step' (.fail e) =>
    unless step' = step do throw .wrong
    hostFail around now e
  | _ => throw .wrong

def hostRest (around now : List Around) (opens : Option (Id × (Val → Prog))) (step : Id) :
    Read Out := hear >>= fun _ => hostEnd around now opens step

variable {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}

/-- A turn that starts with an action that keeps `replaced`. -/
theorem Turn.before_host {α : Type} {m : Read α} {f : α → Read Out} {a : α} {q : Page}
    (read : m page = .ok (a, q)) (rep : q.replaced = page.replaced)
    (h : Turn whole q k around (f a) t) : Turn whole page k around (m >>= f) t := by
  obtain ⟨o, p, r, mode, s, rep', allows⟩ := h
  exact ⟨o, p, (bind_ok read).trans r, mode, s, rep'.trans rep, allows⟩

theorem Syncs.take_host (h : Syncs whole page t k around) {e : Event}
    (pre : (t.emit [e]).trace <+: whole) :
    ∃ q, take page = .ok (e, q) ∧ Syncs whole q (t.emit [e]) k around ∧
      q.replaced = page.replaced := by
  obtain ⟨more, left, all⟩ := h.rest rfl pre
  exact ⟨_, take_eq left, ⟨all, h.fresh, h.canceled, h.noticed, h.errors, h.stack, h.owed,
    h.around⟩, rfl⟩

/-! ## The answer -/

theorem look_shut_host {t : State} (shut : isFree t.stack = false) (o : Out) :
    t.look o = { t with mode := .out o } := by
  unfold State.look
  rw [shut]
  cases t.aborted <;> rfl

/-- What the machine does after the host failed. -/
def answerFail (t : State) (e : Err) : State :=
  match t.aborted, isFree t.stack with
  | some reason, true =>
    if isAbortOf e reason then t.look (.value 0) else (t.throw e .host).look (.thrown t.fresh e)
  | _, _ => t.throw e .host

theorem answerFail_cases (t : State) (e : Err) :
    (t.aborted = none ∧ answerFail t e = t.throw e .host) ∨
    ∃ r, t.aborted = some r ∧
      (((isFree t.stack && isAbort e r) = true ∧ answerFail t e = t.look (.value 0)) ∨
      ((isFree t.stack && isAbort e r) = false ∧
        answerFail t e = (t.throw e .host).look (.thrown t.fresh e))) := by
  cases a : t.aborted with
  | none => exact .inl ⟨rfl, by unfold answerFail; rw [a]⟩
  | some r =>
    refine .inr ⟨r, rfl, ?_⟩
    cases f : isFree t.stack with
    | false =>
      refine .inr ⟨rfl, ?_⟩
      rw [look_shut_host (t := t.throw e .host) f]
      unfold answerFail
      rw [a, f]
      rfl
    | true =>
      have same : isAbortOf e r = isAbort e r := rfl
      cases b : isAbort e r with
      | false => exact .inr ⟨rfl, by unfold answerFail; rw [a, f]; simp [same, b]⟩
      | true => exact .inl ⟨rfl, by unfold answerFail; rw [a, f]; simp [same, b]⟩

theorem pre_answerFail (t : State) (e : Err) : t.trace <+: (answerFail t e).trace := by
  have thrown : t.trace <+: (t.throw e .host).trace := List.prefix_append _ _
  rcases answerFail_cases t e with ⟨_, m⟩ | ⟨r, _, ⟨_, m⟩ | ⟨_, m⟩⟩ <;> rw [m]
  · exact thrown
  · exact pre_look _ _
  · exact thrown.trans (pre_look (t.throw e .host) _)

theorem Turn.hostFail (h : Syncs whole page t k around) {e : Err}
    (pre : (answerFail t e).trace <+: whole) :
    Turn whole page k around (hostFail around (surrounds page.replaced around) e)
      (answerFail t e) := by
  unfold Meaning.hostFail
  refine Turn.before_host (show (get : Read Page) page = .ok (page, page) from rfl) rfl ?_
  rw [h.canceled, h.isOpen]
  rcases answerFail_cases t e with ⟨a, m⟩ | ⟨r, a, ⟨c, m⟩ | ⟨c, m⟩⟩ <;> rw [m] at pre ⊢ <;> rw [a]
  · exact Turn.throws h pre
  · dsimp only
    rw [ite_eq_left c]
    exact Turn.look h (fun _ e => by cases e) pre
  · dsimp only
    rw [c]
    obtain ⟨q, read, s, rep, _⟩ := h.throws (e := e) (by_ := .host) ((pre_look _ _).trans pre)
    exact Turn.before_host read rep (Turn.look s (fun _ e => by cases e) pre)

/-- The step in which the host answers. -/
theorem Turn.answer (h : Syncs whole page t k around) {step : Id}
    {opens : Option (Id × (Val → Prog))} {reply : Reply} (told : reply ≠ .pending)
    (used : ∀ scope r, opens = some (scope, r) → scope < t.fresh)
    (pre : (t.answer step opens reply).trace <+: whole) :
    Turn whole page k around (hostEnd around (surrounds page.replaced around) opens step)
      (t.answer step opens reply) := by
  unfold hostEnd
  cases reply with
  | pending => exact absurd rfl told
  | fail e =>
    have same : t.answer step opens (.fail e) =
      answerFail (t.emit [.ended step (.fail e)]) e := rfl
    rw [same] at pre ⊢
    obtain ⟨q, read, s, rep⟩ := h.take_host ((pre_answerFail _ e).trans pre)
    refine Turn.before_host read rep ?_
    simp only [ite_true]
    rw [← rep]
    exact Turn.hostFail s pre
  | ok v =>
    cases opens with
    | none =>
      have pre' : ((t.emit [.ended step (.ok v)]).look (.value v)).trace <+: whole := pre
      obtain ⟨q, read, s, rep⟩ := h.take_host ((pre_look _ _).trans pre')
      refine Turn.before_host read rep ?_
      simp only [ite_true]
      exact Turn.look s (fun _ e => by cases e) pre'
    | some pair =>
      obtain ⟨scope, release⟩ := pair
      have pre' : (State.look { (t.emit [.ended step (.ok v)]).emit [.owned step scope] with
          stack := State.own scope ⟨some step, release v⟩ t.stack } (.value v)).trace <+: whole :=
        pre
      have pre2 : ((t.emit [.ended step (.ok v)]).emit [.owned step scope]).trace <+: whole :=
        (pre_look { (t.emit [.ended step (.ok v)]).emit [.owned step scope] with
          stack := State.own scope ⟨some step, release v⟩ t.stack } _).trans pre'
      obtain ⟨q, read, s, rep⟩ := h.take_host (e := .ended step (.ok v))
        (List.IsPrefix.trans ⟨_, rfl⟩ pre2)
      refine Turn.before_host read rep ?_
      simp only [ite_true]
      obtain ⟨q2, read2, s2, rep2, _⟩ := s.emit pre2
      refine Turn.before_host read2 rep2 ?_
      have s3 := s2.own (resource := step) (cleanup := release v) (used scope release rfl)
      exact Turn.before_host (show (modify fun page : Page =>
          { page with owed := (scope, step, release v) :: page.owed } : Read Unit) q2 =
            .ok ((), { q2 with owed := (scope, step, release v) :: q2.owed }) from rfl) rfl
        (Turn.look s3 (fun _ e => by cases e) pre')

/-! ## Waiting -/

theorem heeds_hostRest (now : List Around) (opens : Option (Id × (Val → Prog))) (step : Id) :
    Heeds (hostRest around now opens step) := by
  intro page h
  unfold hostRest hostEnd
  rw [bind_ok (hear_eq page)]
  generalize Meaning.hears page = q at h
  obtain ⟨_, _, _, _, _, _, _⟩ := q
  cases h
  trivial

theorem Reaches.before_host {m m' : Read Out} {page' : Page} {s s' : State}
    {is is' : List Input} (same : m page = m' page') (onward : Onward page s is k page' s' is' k)
    (h : Reaches m' page' s' is' k around) : Reaches m page s is k around := by
  unfold Reaches at h ⊢
  rw [same]
  rcases h with h | ⟨o, q, u, js, j, read, lands⟩
  · exact .inl h
  · exact .inr ⟨o, q, u, js, j, read, onward.lands lands⟩

theorem replaced_hears_host (page : Page) : (hears page).replaced = page.replaced := by
  rw [hears_other page]

theorem hostRest_reaches {opens : Option (Id × (Val → Prog))} {step_ : Id} (is : List Input) :
    ∀ page s, s.mode = .wait step_ opens → Fits page s is k around →
      (∀ scope r, opens = some (scope, r) → scope < s.fresh) →
      Reaches (hostRest around (surrounds page.replaced around) opens step_)
        page s is k around := by
  induction is with
  | nil => exact fun page s _ fits _ => .inl (heeds_hostRest _ _ _ page fits.over)
  | cons i rest ih =>
    intro page s mode fits used
    have moved : step i s = (s.hear i.cancel).answer step_ opens i.reply := by
      unfold step
      rw [mode]
    obtain ⟨mode', stack, fresh, noticed, errors⟩ := hear_keeps s i.cancel
    have one : Onward page s (i :: rest) k (hears page) (step i s) rest k :=
      ⟨⟨[i], rfl, rfl⟩, by rw [replaced_hears_host]; exact .same⟩
    by_cases told : i.reply = .pending
    · rw [told] at moved
      have moved : step i s = s.hear i.cancel := moved
      have fits' : Fits (hears page) (step i s) rest k around := by
        refine fits.hears.silent ?_ ?_ ?_ ?_ ?_ ?_ fits.hears.around <;> rw [moved] <;>
          first | assumption | exact stack.trans fits.hears.stack
      have later := ih (hears page) (step i s) (by rw [moved, mode', mode]) fits'
        (by rw [moved, fresh]; exact used)
      refine Reaches.before_host ?_ one later
      unfold hostRest
      rw [bind_ok (hear_eq page), bind_ok (hear_eq (hears page)), hears_hears,
        replaced_hears_host]
    · have loud : Loud (s.hear i.cancel) (step i s) := by
        rw [moved]
        cases r : i.reply with
        | pending => exact absurd r told
        | ok v =>
          refine .of (.ended step_ (.ok v)) (fun _ h => by cases h) ?_
          cases opens with
          | none => exact pre_look ((s.hear i.cancel).emit [.ended step_ (.ok v)]) _
          | some pair =>
            obtain ⟨scope, release⟩ := pair
            obtain ⟨es, grown⟩ := pre_look
              { ((s.hear i.cancel).emit [.ended step_ (.ok v)]).emit [.owned step_ scope] with
                stack := State.own scope ⟨some step_, release v⟩ (s.hear i.cancel).stack }
              (.value v)
            exact ⟨[.owned step_ scope] ++ es, by rw [← List.append_assoc]; exact grown⟩
        | fail e =>
          refine .of (.ended step_ (.fail e)) (fun _ h => by cases h) ?_
          exact pre_answerFail ((s.hear i.cancel).emit [.ended step_ (.fail e)]) e
      have turn := Turn.answer (fits.begins loud) told (step := step_) (opens := opens)
        (by rw [fresh]; exact used) (moved ▸ pre_after (step i s) rest)
      rw [← moved, replaced_hears_host] at turn
      obtain ⟨o, q, u, js, j, read, lands⟩ := turn.reaches one fits.reached
      exact .inr ⟨o, q, u, js, j, (bind_ok (hear_eq page)).trans read, lands⟩

/-! ## The start of a step of the host -/

/-- The first step is over, and the host has to answer. -/
def Waits (whole : Trace) (page : Page) (k : Stack) (around : List Around) (m : Read Out)
    (t : State) : Prop :=
  ∃ q step opens, m page = hostRest around (surrounds page.replaced around) opens step q ∧
    t.mode = .wait step opens ∧ Syncs whole q t k around ∧ q.replaced = page.replaced ∧
    ∀ scope r, opens = some (scope, r) → scope < t.fresh

def waiting (t : State) (opens : Option (Id × (Val → Prog))) : State :=
  { t with mode := .wait t.fresh opens, fresh := t.fresh + 1 }.emit
    [.began t.fresh opens.isSome !isFree t.stack]

theorem start_refused {t : State} {x : Exit}
    (shut : seek (fun _ => false) false none t.stack = .refused x) (b : Option Err)
    (opens : Option (Id × (Val → Prog))) : t.start b opens = refusal t x .refused := by
  unfold State.start
  rw [shut]
  rfl

theorem start_cases {t : State} (no : ∀ x, seek (fun _ => false) false none t.stack ≠ .refused x)
    (b : Option Err) (opens : Option (Id × (Val → Prog))) :
    ((t.aborted.isSome && isFree t.stack) = true ∧ t.start b opens = t.look (.value 0)) ∨
    ((t.aborted.isSome && isFree t.stack) = false ∧
      ((∃ e, isFree t.stack = true ∧
        t.start b opens = (t.throw e .runner).leave (.defect t.fresh e)) ∨
      t.start b opens = waiting t opens)) := by
  obtain ⟨_, stack, _, aborted, _, _, _⟩ := t
  unfold State.start waiting
  dsimp only at no ⊢
  generalize seek (fun _ => false) false none stack = sought at no ⊢
  generalize isFree stack = free
  cases sought with
  | refused x => exact absurd rfl (no x)
  | _ =>
    cases aborted <;> cases free <;> cases b <;> first
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr ⟨rfl, .inr rfl⟩
      | exact .inr ⟨rfl, .inl ⟨_, rfl, rfl⟩⟩

theorem Turn.host (h : Syncs whole page t k around) {b : Option Err}
    {opens : Option (Id × (Val → Prog))}
    (used : ∀ scope r, opens = some (scope, r) → scope < t.fresh)
    (pre : (t.start b opens).trace <+: whole) :
    Turn whole page k around (host around opens) (t.start b opens) ∨
      Waits whole page k around (host around opens) (t.start b opens) := by
  have got : (get : Read Page) page = .ok (page, page) := rfl
  cases shut : forbids (surrounds page.replaced around) with
  | some x =>
    left
    rw [start_refused (h.refused shut)] at pre ⊢
    unfold Meaning.host
    refine Turn.before_host (here_eq _ _) rfl ?_
    rw [shut]
    exact Turn.refuse h shut pre
  | none =>
    rcases start_cases (h.notRefused shut) b opens with
      ⟨c, m⟩ | ⟨c, ⟨e, free, m⟩ | m⟩ <;> rw [m] at pre ⊢
    · left
      unfold Meaning.host
      refine Turn.before_host (here_eq _ _) rfl ?_
      rw [shut]
      refine Turn.before_host got rfl ?_
      rw [h.canceled, h.isOpen, ite_eq_left c]
      exact Turn.look h (fun _ e => by cases e) pre
    · left
      unfold Meaning.host
      refine Turn.before_host (here_eq _ _) rfl ?_
      rw [shut]
      refine Turn.before_host got rfl ?_
      rw [h.canceled, h.isOpen, c]
      obtain ⟨q, read, s, rep, _⟩ := h.number
      refine Turn.before_host read rep ?_
      obtain ⟨q2, read2, s2, rep2⟩ := s.take_host (e := .raised t.fresh e .runner) pre
      refine Turn.before_host read2 rep2 ?_
      simp only [free, decide_true, Bool.and_self, ite_true]
      refine ⟨_, q2, rfl, rfl, s2.mode _, rfl, fun x _ => ?_⟩
      rw [rep2, rep]
      exact allows_open x (h.isOpen.trans free)
    · right
      obtain ⟨q, read, s, rep, _⟩ := h.number
      obtain ⟨q2, read2, s2, rep2⟩ := s.take_host
        (e := .began t.fresh opens.isSome !isFree t.stack) pre
      refine ⟨q2, t.fresh, opens, ?_, rfl, s2.mode _, rep2.trans rep,
        fun scope r e => Nat.lt_succ_of_lt (used scope r e)⟩
      unfold Meaning.host
      rw [bind_ok (here_eq _ _), shut]
      refine (bind_ok got).trans ?_
      rw [h.canceled, h.isOpen, c]
      refine (bind_ok read).trans ((bind_ok read2).trans ?_)
      simp only [ite_true]
      rw [← h.isOpen]
      rfl

/-- A construct that is over after one step, or waits for the host after it. -/
theorem next_ends {p : Prog} (body : List Around → List Around → Read Out)
    (reading : ∀ around, reads 1 around p = opening (here around >>= body around))
    (loud : ∀ (t : State) b, Loud t (t.begin b p))
    (turns : ∀ whole page (t : State) k around b, Syncs whole page t k around →
      Distinct (namesIn t.stack) t.fresh → (t.begin b p).trace <+: whole →
      Turn whole page k around (body around (surrounds page.replaced around)) (t.begin b p) ∨
      Waits whole page k around (body around (surrounds page.replaced around)) (t.begin b p)) :
    Next p := by
  intro most _ around page s is k _ mode fits
  refine ⟨1, ?_⟩
  cases is with
  | nil => exact .inl (heeds_reads 0 around p page fits.over)
  | cons i rest =>
    have moved := step_run mode i
    have loud' : Loud (s.hear i.cancel) (step i s) := moved ▸ loud _ _
    have syncs := fits.begins loud'
    have pre := pre_after (step i s) rest
    have distinct : Distinct (namesIn (s.hear i.cancel).stack) (s.hear i.cancel).fresh := by
      obtain ⟨q, world, e⟩ := fits.reached
      exact (State.same_hear s i.cancel).numbered (e ▸ distinct_run q world)
    have one : Onward page s (i :: rest) k (hears page) (step i s) rest k :=
      ⟨⟨[i], rfl, rfl⟩, by rw [replaced_hears_host]; exact .same⟩
    have read := reads_loud (reading around) syncs loud' pre
    have turn := turns _ _ _ _ _ i.breaks syncs distinct (moved ▸ pre)
    rw [← moved] at turn
    rcases turn with turn | ⟨q, no, opens, same, mode', syncs', rep, used⟩
    · obtain ⟨o, q, u, js, j, r, lands⟩ := turn.reaches one fits.reached
      exact .inr ⟨o, q, u, js, j, read.trans r, lands⟩
    · have later := hostRest_reaches rest q (step i s) mode' (syncs'.fits fits.reached) used
      rw [rep] at later
      refine Reaches.before_host (read.trans same) ?_ later
      exact ⟨one.used, by rw [rep, replaced_hears_host]; exact .same⟩

theorem loud_start (t : State) (b : Option Err) (opens : Option (Id × (Val → Prog))) (by_ : By) :
    Loud t (t.start b opens by_) := by
  obtain ⟨_, stack, _, aborted, _, _, _⟩ := t
  unfold State.start State.look
  dsimp only
  generalize seek (fun _ => false) false none stack = sought
  generalize isFree stack = free
  cases sought <;> cases aborted <;> cases free <;> cases b <;> first
    | exact loud_refusal _ _ .refused
    | exact ⟨_, [], rfl, fun _ h => by cases h⟩

theorem hostFits : HostFits :=
  next_ends (fun around _ => host around none) (fun _ => by rw [reads]; rfl)
    (fun t b => loud_start t b none .runner) fun _ _ _ _ _ _ syncs _ pre =>
      Turn.host syncs (fun _ _ e => by cases e) pre


end Cringle.Tracked.Meaning
