import CzeroPart
import CzeroSeek
/-! What the proofs of all constructs share: steps that record events.

`Syncs` holds between two events of one step. The machine's rules are functions on states, so `t` is
a state that the rule has built so far, and `whole` is the trace of the run to its end. Each lemma
here takes one rule of the machine and runs the part of the reader that goes with it. -/
namespace Cringle.Tracked.Meaning

/-- The page has read exactly what `t` has recorded. Nothing is said about the mode of `t`. -/
structure Syncs (whole : Trace) (page : Page) (t : State) (k : Stack) (around : List Around) :
    Prop where
  left : whole = t.trace ++ page.left
  fresh : page.fresh = t.fresh
  canceled : page.canceled = t.aborted
  noticed : page.noticed = t.noticed
  errors : page.errors.Perm t.errors
  stack : t.stack = fill page.owed k
  owed : ∀ o ∈ page.owed, o.1 < t.fresh
  around : norm (surrounds page.replaced around) = norm (view none k)

/-- The reader's `m` ends with the outcome of the machine's state `t`, at the same place. -/
def Turn (whole : Trace) (page : Page) (k : Stack) (around : List Around) (m : Read Out)
    (t : State) : Prop :=
  ∃ out page', m page = .ok (out, page') ∧ t.mode = .out out ∧ Syncs whole page' t k around ∧
    page'.replaced = page.replaced ∧
    ∀ x, out = .leave x → Allows (surrounds page'.replaced around) x

/-- A rule takes `t` to `t'` and records something. Its first event is no cancellation. -/
def Loud (t t' : State) : Prop :=
  ∃ e es, t'.trace = t.trace ++ e :: es ∧ ∀ r, e ≠ .cancel r

theorem Loud.of {t t' : State} (e : Event) (noise : ∀ r, e ≠ .cancel r)
    (pre : (t.emit [e]).trace <+: t'.trace) : Loud t t' := by
  obtain ⟨es, h⟩ := pre
  exact ⟨e, es, by rw [← h]; simp [State.emit], noise⟩

theorem pre_of_grows {t t' : State} (h : ∃ more, t'.trace = t.trace ++ more) :
    t.trace <+: t'.trace := h.imp fun _ e => e.symm

theorem pre_look (t : State) (o : Out) : t.trace <+: (t.look o).trace :=
  pre_of_grows ((t.quiet_look o).grows.imp fun _ h => h.1)

theorem pre_note (t : State) (es : List (Nat × Err)) : t.trace <+: (t.note es).trace :=
  pre_of_grows ((t.quiet_note es).grows.imp fun _ h => h.1)

theorem pre_endBlock (t : State) (o : Out) : t.trace <+: (t.endBlock o).trace :=
  pre_of_grows ((t.quiet_endBlock o).grows.imp fun _ h => h.1)

theorem pre_after (s : State) (is : List Input) : s.trace <+: (after s is).trace :=
  ⟨_, (after_trace is s).symm⟩

/-- The reader's `look`, once it knows what the machine knows. -/
def looks (canceled : Option Err) (open_ : Bool) (out : Out) : Read Out :=
  match canceled, open_, out with
  | some reason, true, .value _ => atOnce .seen >>= fun _ => pure (.leave (.cancelled reason))
  | some reason, true, .thrown no e => atOnce .seen >>= fun _ =>
    pure (.leave (if isAbort e reason then .cancelled reason else .defect no e))
  | _, _, _ => pure out

/-- A look changes nothing, or the runner sees the cancellation. -/
theorem look_cases (t : State) (o : Out) :
    (t.look o = { t with mode := .out o } ∧ looks t.aborted (isFree t.stack) o = pure o) ∨
    (isFree t.stack = true ∧ ∃ x, t.look o = (t.emit [.seen]).leave x ∧
      looks t.aborted (isFree t.stack) o = atOnce .seen >>= fun _ => pure (.leave x)) := by
  obtain ⟨_, stack, _, aborted, _, _, _⟩ := t
  unfold State.look
  dsimp only
  cases isFree stack <;> cases aborted <;> cases o <;> first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr ⟨rfl, _, rfl, rfl⟩

theorem endBlock_free {t : State}
    (no : ∀ x, seek (fun _ => false) false none t.stack ≠ .refused x) (o : Out) :
    t.endBlock o = t.look o := by
  unfold State.endBlock
  generalize seek (fun _ => false) false none t.stack = sought at no ⊢
  cases sought <;> cases o <;> first | rfl | exact absurd rfl (no _)

theorem unanswered_shut {t : State} (shut : isFree t.stack = false) :
    t.unanswered = t.throw .unhandled .library := by
  unfold State.unanswered
  rw [shut]
  rfl

/-- Outside the library's cleanup, a request that nobody answers ends the run, unless it was
canceled. -/
theorem unanswered_ends {t : State} (free : isFree t.stack = true)
    (no : ∀ x, seek (fun _ => false) false none t.stack ≠ .refused x) :
    t.unanswered = if t.aborted.isSome then t.look (.value 0)
      else (t.throw .unhandled .unanswered).leave (.defect t.fresh .unhandled) := by
  obtain ⟨_, stack, _, aborted, _, _, _⟩ := t
  unfold State.unanswered State.start
  dsimp only at free no ⊢
  generalize seek (fun _ => false) false none stack = sought at no ⊢
  rw [free]
  cases sought <;> cases aborted <;> first | rfl | exact absurd rfl (no _)

theorem forbids_open : ∀ {a : List Around}, isOpen a = true → forbids a = none
  | [], _ => rfl
  | .closing _ :: _, h => by simp [isOpen] at h
  | .cleanup :: _, _ => rfl
  | .handler .. :: rest, h => forbids_open (a := rest) (by simpa [isOpen] using h)
  | .scope _ :: rest, h => forbids_open (a := rest) (by simpa [isOpen] using h)
  | .recovery .. :: rest, h => forbids_open (a := rest) (by simpa [isOpen] using h)

theorem SameHandler.swap {c : Bool} {k : Stack} {s : Sought}
    {a b : Found (Id × (Val → Prog) × List Around)} (h : SameHandler c k s a)
    (h' : SameFound a b) : SameHandler c k s b := by
  rcases a with ⟨_, _, _⟩ | _ | _ <;> rcases b with ⟨_, _, _⟩ | _ | _ <;>
    first | exact False.elim h' | skip
  · obtain ⟨rfl, rfl, same⟩ := h'
    rcases s with ⟨f, _⟩ | _ | _ <;> first | exact False.elim h | skip
    cases f <;> first
      | exact False.elim h
      | exact ⟨h.1, h.2.1, h.2.2.1, same.symm.trans h.2.2.2⟩
  · exact h
  · cases (show _ = _ from h')
    exact h

section
variable {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}

/-! ## What the reader sees around the code -/

theorem Syncs.view (h : Syncs whole page t k around) :
    norm (surrounds page.replaced around) = norm (Meaning.view none t.stack) := by
  rw [h.around, h.stack, view_fill]

theorem Syncs.isOpen (h : Syncs whole page t k around) :
    Meaning.isOpen (surrounds page.replaced around) = isFree t.stack := by
  rw [← isOpen_norm, h.view, isOpen_norm, view_open]

theorem Syncs.forbids (h : Syncs whole page t k around) :
    Meaning.forbids (surrounds page.replaced around) =
      Meaning.forbids (Meaning.view none t.stack) := by
  rw [← forbids_norm, h.view, forbids_norm]

/-- The reader finds an exit that forbids requests, and so does the machine. -/
theorem Syncs.refused (h : Syncs whole page t k around) {x : Exit}
    (shut : Meaning.forbids (surrounds page.replaced around) = some x) :
    seek (fun _ => false) false none t.stack = .refused x := by
  rw [view_forbids, ← h.forbids, shut]

theorem Syncs.notRefused (h : Syncs whole page t k around)
    (free : Meaning.forbids (surrounds page.replaced around) = none) (x : Exit) :
    seek (fun _ => false) false none t.stack ≠ .refused x :=
  view_allowed _ _ (h.forbids ▸ free) x

theorem Syncs.taker (h : Syncs whole page t k around) {s : Stop} {want : Frame → Bool}
    (wants : WantsStop s want) :
    SameTaker (seek want false none t.stack) (takerOf s (surrounds page.replaced around)) := by
  rw [← takerOf_norm, h.view, takerOf_norm]
  exact view_taker wants _ _

theorem Syncs.scope (h : Syncs whole page t k around) {want : Frame → Bool}
    (wants : WantsScope want) : SameScope t.stack (seek want false none t.stack)
      (scopeOf false (surrounds page.replaced around)) := by
  rw [← scopeOf_norm, h.view, scopeOf_norm]
  exact view_scope wants _ _ _

/-- Of two answers that say the same, the machine's fits both. -/
theorem Syncs.handler (h : Syncs whole page t k around) {key : Nat} {want : Frame → Bool}
    (wants : WantsKey key want) (once : (namesIn t.stack).Nodup) :
    SameHandler false t.stack (seek want false none t.stack)
      (handlerOf key false (surrounds page.replaced around)) := by
  have machine := view_handler wants t.stack once false none
  have reader := (handlerOf_norm key (Meaning.view none t.stack)).symm.trans
    (h.view ▸ handlerOf_norm key (surrounds page.replaced around))
  exact machine.swap reader

theorem allows_forbids {x : Exit} : ∀ {a : List Around}, forbids a = some x → Allows a x
  | .closing _ :: _, h => by cases h; rfl
  | .cleanup :: _, h => by cases h
  | .handler .. :: rest, h => allows_forbids (a := rest) h
  | .scope _ :: rest, h => allows_forbids (a := rest) h
  | .recovery .. :: rest, h => .inr (allows_forbids (a := rest) h)

theorem allows_open (x : Exit) : ∀ {a : List Around}, isOpen a = true → Allows a x
  | [], _ => trivial
  | .closing _ :: _, h => by simp [isOpen] at h
  | .cleanup :: _, h => by simp [isOpen] at h
  | .handler .. :: rest, h => allows_open x (a := rest) (by simpa [isOpen] using h)
  | .scope _ :: rest, h => allows_open x (a := rest) (by simpa [isOpen] using h)
  | .recovery .. :: rest, h => .inr (allows_open x (a := rest) (by simpa [isOpen] using h))

/-! ## Events, numbers and errors -/

/-- Only the mode differs, and `Syncs` does not look at it. -/
theorem Syncs.mode (h : Syncs whole page t k around) (m : Mode) :
    Syncs whole page { t with mode := m } k around :=
  ⟨h.left, h.fresh, h.canceled, h.noticed, h.errors, h.stack, h.owed, h.around⟩

theorem Syncs.rest (h : Syncs whole page t k around) {t' : State} {es : Trace}
    (trace : t'.trace = t.trace ++ es) (pre : t'.trace <+: whole) :
    ∃ more, page.left = es ++ more ∧ whole = t'.trace ++ more := by
  obtain ⟨more, e⟩ := pre
  refine ⟨more, ?_, e.symm⟩
  rw [trace, h.left, List.append_assoc] at e
  exact (List.append_cancel_left e).symm

theorem Syncs.emit (h : Syncs whole page t k around) {e : Event}
    (pre : (t.emit [e]).trace <+: whole) :
    ∃ page', atOnce e page = .ok ((), page') ∧ Syncs whole page' (t.emit [e]) k around ∧
      page'.replaced = page.replaced ∧ page'.owed = page.owed := by
  obtain ⟨more, left, all⟩ := h.rest rfl pre
  exact ⟨_, atOnce_eq left, ⟨all, h.fresh, h.canceled, h.noticed, h.errors, h.stack, h.owed,
    h.around⟩, rfl, rfl⟩

theorem Syncs.number (h : Syncs whole page t k around) :
    ∃ page', number page = .ok (t.fresh, page') ∧
      Syncs whole page' { t with fresh := t.fresh + 1 } k around ∧
      page'.replaced = page.replaced ∧ page'.owed = page.owed :=
  ⟨{ page with fresh := page.fresh + 1 }, by rw [← h.fresh]; rfl,
    ⟨h.left, congrArg (· + 1) h.fresh, h.canceled, h.noticed, h.errors, h.stack,
      fun o m => Nat.lt_succ_of_lt (h.owed o m), h.around⟩, rfl, rfl⟩

theorem Syncs.raised (h : Syncs whole page t k around) {e : Err} {by_ : By}
    (pre : (t.throw e by_).trace <+: whole) :
    ∃ page', raised e by_ page = .ok (t.fresh, page') ∧
      Syncs whole page' (t.throw e by_) k around ∧
      page'.replaced = page.replaced ∧ page'.owed = page.owed := by
  obtain ⟨p, r, s, rep, owed⟩ := h.number
  obtain ⟨q, r', s', rep', owed'⟩ := s.emit (e := .raised t.fresh e by_) pre
  refine ⟨q, ?_, s'.mode _, rep'.trans rep, owed'.trans owed⟩
  unfold Meaning.raised
  rw [bind_ok r, bind_ok r']
  rfl

theorem Syncs.throws (h : Syncs whole page t k around) {e : Err} {by_ : By}
    (pre : (t.throw e by_).trace <+: whole) :
    ∃ page', throws e by_ page = .ok (.thrown t.fresh e, page') ∧
      Syncs whole page' (t.throw e by_) k around ∧
      page'.replaced = page.replaced ∧ page'.owed = page.owed := by
  obtain ⟨p, r, s⟩ := h.raised pre
  refine ⟨p, ?_, s⟩
  unfold Meaning.throws
  rw [bind_ok r]
  rfl

theorem state_notice (s : State) (no : Nat) :
    (s.notice no).trace = s.trace ++ tells s.noticed no ∧
    (s.notice no).noticed = catches s.noticed no ∧ (s.notice no).stack = s.stack ∧
    (s.notice no).fresh = s.fresh ∧ (s.notice no).aborted = s.aborted ∧
    (s.notice no).errors = s.errors := by
  unfold State.notice tells catches
  by_cases c : s.noticed.contains no = true
  · rw [ite_eq_left c, ite_eq_left c, ite_eq_left c]
    exact ⟨(List.append_nil _).symm, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Syncs.notice (h : Syncs whole page t k around) {no : Nat}
    (pre : (t.notice no).trace <+: whole) :
    ∃ page', notice no page = .ok ((), page') ∧ Syncs whole page' (t.notice no) k around ∧
      page'.replaced = page.replaced ∧ page'.owed = page.owed := by
  obtain ⟨trace, noticed, stack, fresh, aborted, errors⟩ := state_notice t no
  obtain ⟨more, left, all⟩ := h.rest trace pre
  refine ⟨_, notice_eq (h.noticed ▸ left), ⟨all, h.fresh.trans fresh.symm,
    h.canceled.trans aborted.symm, ?_, errors ▸ h.errors, stack.trans h.stack, fresh ▸ h.owed,
    h.around⟩, rfl, rfl⟩
  rw [noticed, h.noticed]

theorem Syncs.note (h : Syncs whole page t k around) {no : Nat} {e : Err}
    (pre : (t.note [(no, e)]).trace <+: whole) :
    ∃ page', note no e page = .ok ((), page') ∧ Syncs whole page' (t.note [(no, e)]) k around ∧
      page'.replaced = page.replaced ∧ page'.owed = page.owed := by
  obtain ⟨trace, noticed, stack, fresh, aborted, errors⟩ := state_note t no e
  obtain ⟨more, left, all⟩ := h.rest trace pre
  refine ⟨_, note_eq (h.noticed ▸ left), ⟨all, h.fresh.trans fresh.symm,
    h.canceled.trans aborted.symm, ?_, (h.errors.append_right _).trans errors,
    stack.trans h.stack, fresh ▸ h.owed, h.around⟩, rfl, rfl⟩
  rw [noticed, h.noticed]

/-! ## Rules that end with an outcome -/

theorem Syncs.stays (h : Syncs whole page t k around) {o : Out}
    (allows : ∀ x, o = .leave x → Allows (surrounds page.replaced around) x) :
    Turn whole page k around (pure o) { t with mode := .out o } :=
  ⟨o, page, rfl, rfl, h.mode _, rfl, allows⟩

theorem Turn.throws (h : Syncs whole page t k around) {e : Err} {by_ : By}
    (pre : (t.throw e by_).trace <+: whole) :
    Turn whole page k around (Meaning.throws e by_) (t.throw e by_) := by
  obtain ⟨p, r, s, rep, _⟩ := h.throws pre
  exact ⟨_, p, r, rfl, s, rep, fun _ e => by cases e⟩

/-- Both `State.refuse` and `State.endEarly` are this, by `rfl`. -/
def refusal (t : State) (x : Exit) (e : Err) : State :=
  (({ t with fresh := t.fresh + 1 }.emit [.raised t.fresh e .library]).note
    [(t.fresh, e)]).leave x

theorem Turn.refuse (h : Syncs whole page t k around) {x : Exit} {e : Err}
    (shut : forbids (surrounds page.replaced around) = some x)
    (pre : (refusal t x e).trace <+: whole) :
    Turn whole page k around (Meaning.refuse x e) (refusal t x e) := by
  have pre' : (({ t with fresh := t.fresh + 1 }.emit [.raised t.fresh e .library]).note
      [(t.fresh, e)]).trace <+: whole := pre
  obtain ⟨p, r, s, rep, _⟩ := h.raised (e := e) (by_ := .library)
    ((pre_note ({ t with fresh := t.fresh + 1 }.emit [.raised t.fresh e .library]) _).trans pre')
  have s : Syncs whole p ({ t with fresh := t.fresh + 1 }.emit [.raised t.fresh e .library])
    k around := s.mode _
  obtain ⟨q, r', s', rep', _⟩ := s.note (no := t.fresh) (e := e) pre'
  refine ⟨.leave x, q, ?_, rfl, s'.mode _, rep'.trans rep, fun y e => ?_⟩
  · unfold Meaning.refuse
    rw [bind_ok r, bind_ok r']
    rfl
  · cases e
    rw [rep', rep]
    exact allows_forbids shut

theorem Turn.look (h : Syncs whole page t k around) {o : Out}
    (allows : ∀ x, o = .leave x → Allows (surrounds page.replaced around) x)
    (pre : (t.look o).trace <+: whole) :
    Turn whole page k around (Meaning.look around o) (t.look o) := by
  have every (open_ : isFree t.stack = true) (x : Exit) :
      Allows (surrounds page.replaced around) x := allows_open x (h.isOpen.trans open_)
  have reader : Meaning.look around o page = looks t.aborted (isFree t.stack) o page := by
    unfold Meaning.look
    rw [bind_ok (show (get : Read Page) page = .ok (page, page) from rfl), bind_ok (here_eq _ _),
      h.canceled, h.isOpen]
    rfl
  unfold Turn
  rw [reader]
  rcases look_cases t o with ⟨machine, same⟩ | ⟨open_, x, machine, same⟩
  · rw [machine, same]
    exact h.stays allows
  · rw [machine] at pre ⊢
    rw [same]
    obtain ⟨p, r, s, rep, _⟩ := h.emit (e := .seen) pre
    exact ⟨_, p, by rw [bind_ok r]; rfl, rfl, s.mode _, rep, fun y _ => rep ▸ every open_ y⟩

theorem Turn.endBlock (h : Syncs whole page t k around) {o : Out}
    (allows : ∀ x, o = .leave x → Allows (surrounds page.replaced around) x)
    (pre : (t.endBlock o).trace <+: whole) :
    Turn whole page k around (Meaning.endBlock around o) (t.endBlock o) := by
  unfold Meaning.endBlock Turn
  rw [bind_ok (here_eq _ _)]
  cases shut : Meaning.forbids (surrounds page.replaced around) with
  | none =>
    rw [endBlock_free (h.notRefused shut)] at pre ⊢
    cases o <;> exact Turn.look h allows pre
  | some x =>
    unfold State.endBlock at pre ⊢
    rw [h.refused shut] at pre ⊢
    cases o with
    | value v => exact Turn.refuse h shut pre
    | leave y => exact Turn.look h allows pre
    | thrown no e =>
      dsimp only at pre ⊢
      have first := (t.note [(no, e)]).quiet_endEarly x
      obtain ⟨p, r, s, rep, _⟩ := h.note (no := no) (e := e)
        ((pre_of_grows (first.grows.imp fun _ h => h.1)).trans pre)
      obtain ⟨o, q, r', rest⟩ := Turn.refuse s (x := x) (e := .endedEarly) (rep ▸ shut) pre
      exact ⟨o, q, by rw [bind_ok r]; exact r', rest.1, rest.2.1, rest.2.2.1.trans rep, rest.2.2.2⟩

theorem Turn.unanswered (h : Syncs whole page t k around) (pre : t.unanswered.trace <+: whole) :
    Turn whole page k around (Meaning.unanswered around) t.unanswered := by
  unfold Meaning.unanswered Turn
  rw [bind_ok (here_eq _ _), h.isOpen]
  cases f : isFree t.stack with
  | false =>
    rw [unanswered_shut f] at pre ⊢
    obtain ⟨o, p, r, rest⟩ := Turn.throws h pre
    exact ⟨o, p, r, rest⟩
  | true =>
    have open_ := h.isOpen.trans f
    rw [unanswered_ends f (h.notRefused (forbids_open open_))] at pre ⊢
    cases a : t.aborted.isSome with
    | true =>
      rw [a] at pre
      obtain ⟨o, p, r, rest⟩ := Turn.look h (o := .value 0) (fun _ e => by cases e) pre
      refine ⟨o, p, ?_, rest⟩
      refine (bind_ok (show (get : Read Page) page = .ok (page, page) from rfl)).trans ?_
      rw [h.canceled, a]
      exact r
    | false =>
      rw [a] at pre
      obtain ⟨p, r, s, rep, _⟩ := h.raised (e := .unhandled) (by_ := .unanswered) pre
      refine ⟨_, p, ?_, rfl, s.mode _, rep, fun x _ => rep ▸ allows_open x open_⟩
      refine (bind_ok (show (get : Read Page) page = .ok (page, page) from rfl)).trans ?_
      rw [h.canceled, a]
      exact (bind_ok r).trans rfl

end
end Cringle.Tracked.Meaning
