import CzeroTrace
import CzeroFuel
import CzeroGrows
/-! How the reader moves through a page, and how `Fits` goes from one step to the next. -/
namespace Cringle.Tracked.Meaning

theorem bind_ok {α β : Type} {m : Read α} {f : α → Read β} {page page' : Page} {a : α}
    (h : m page = .ok (a, page')) : (m >>= f) page = f a page' := by
  simp [Bind.bind, StateT.bind, h, Except.bind]

theorem bind_error {α β : Type} {m : Read α} {f : α → Read β} {page : Page} {e : Halt}
    (h : m page = .error e) : (m >>= f) page = .error e := by
  simp [Bind.bind, StateT.bind, h, Except.bind]

theorem hear_eq (page : Page) : hear page = .ok ((), hears page) := rfl

theorem here_eq (around : List Around) (page : Page) :
    here around page = .ok (surrounds page.replaced around, page) := by
  obtain ⟨_, _, _, _, _, _, r⟩ := page
  cases r <;> rfl

theorem atOnce_eq {page : Page} {e : Event} {es : Trace} (h : page.left = e :: es) :
    atOnce e page = .ok ((), { page with left := es }) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := page
  cases h
  simp [atOnce, take, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet]

theorem event_eq {page : Page} {e : Event} {es : Trace} (h : (hears page).left = e :: es) :
    event e page = .ok ((), { hears page with left := es }) := by
  unfold event
  rw [bind_ok (hear_eq page)]
  exact atOnce_eq h

/-! ## The end of the trace -/

/-- As `Stops`, with nothing at all left. -/
def Done {α : Type} : Except Halt (α × Page) → Prop
  | .error .cut => True
  | .ok (_, page) => page.left = []
  | _ => False

/-- With nothing left to read, the reader finds no fault. This is for code within a step. -/
def Calm {α : Type} (m : Read α) : Prop := ∀ page, page.left = [] → Done (m page)

/-- The same where a cancellation may be left. This is for code that hears first. -/
def Heeds {α : Type} (m : Read α) : Prop := ∀ page, (hears page).left = [] → Stops (m page)

theorem hears_nil {page : Page} (h : page.left = []) : hears page = page := by
  obtain ⟨_, _, _, _, _, _, _⟩ := page
  cases h
  rfl

theorem Done.stops {α : Type} {r : Except Halt (α × Page)} (h : Done r) : Stops r := by
  unfold Done at h
  split at h
  · trivial
  · exact (congrArg Page.left (hears_nil h)).trans h
  · exact h.elim

theorem Calm.heeds {α : Type} {m : Read α} (h : Calm m) : Heeds (hear >>= fun _ => m) :=
  fun page e => by rw [bind_ok (hear_eq page)]; exact (h _ e).stops

theorem heeds_pure {α : Type} (a : α) : Heeds (pure a : Read α) := fun _ h => h

theorem stops_bind {α β : Type} {m : Read α} {f : α → Read β} {page : Page} (h : Stops (m page))
    (h' : ∀ a, Heeds (f a)) : Stops ((m >>= f) page) := by
  cases r : m page with
  | error e => rw [bind_error r]; rw [r] at h; cases e <;> first | trivial | exact h.elim
  | ok x => rw [bind_ok r]; rw [r] at h; exact h' _ _ h

theorem Calm.bind {α β : Type} {m : Read α} {f : α → Read β} (h : Calm m)
    (h' : ∀ a, Calm (f a)) : Calm (m >>= f) := by
  intro page e
  have h := h page e
  cases r : m page with
  | error e => rw [bind_error r]; rw [r] at h; cases e <;> first | trivial | exact h.elim
  | ok x => rw [bind_ok r]; rw [r] at h; exact h' _ _ h

theorem Heeds.bind {α β : Type} {m : Read α} {f : α → Read β} (h : Heeds m)
    (h' : ∀ a, Heeds (f a)) : Heeds (m >>= f) := fun page e => stops_bind (h page e) h'

theorem calm_pure {α : Type} (a : α) : Calm (pure a : Read α) := fun _ h => h

theorem calm_take : Calm take := by
  rintro ⟨_, _, _, _, _, _, _⟩ h
  cases h
  trivial

theorem calm_hear : Calm hear := by
  rintro ⟨_, _, _, _, _, _, _⟩ h
  cases h
  rfl

theorem calm_get : Calm (get : Read Page) := fun _ h => h

theorem calm_modify {f : Page → Page} (h : ∀ page, (f page).left = page.left) :
    Calm (modify f : Read Unit) := fun page e => (h page).trans e

theorem calm_cut {α : Type} : Calm (throw .cut : Read α) := fun _ _ => trivial

theorem calm_atOnce (e : Event) : Calm (atOnce e) := by
  rintro ⟨_, _, _, _, _, _, _⟩ h
  cases h
  trivial

theorem heeds_event (e : Event) : Heeds (event e) := (calm_atOnce e).heeds

theorem calm_here (around : List Around) : Calm (here around) := fun page h => by
  rw [here_eq]; exact h

theorem calm_number : Calm number := fun _ h => h

theorem calm_raised (e : Err) (by_ : By) : Calm (raised e by_) :=
  calm_number.bind fun _ => (calm_atOnce _).bind fun _ => calm_pure _

theorem calm_notice (no : Nat) : Calm (notice no) := by
  unfold notice
  refine calm_get.bind fun page => ?_
  split
  · exact calm_pure _
  · exact (calm_atOnce _).bind fun _ => calm_modify fun _ => rfl

theorem calm_note (no : Nat) (e : Err) : Calm (note no e) :=
  (calm_notice no).bind fun _ => calm_modify fun _ => rfl

theorem heeds_reads (n : Nat) (around : List Around) (p : Prog) :
    Heeds (reads (n + 1) around p) := by
  intro page h
  rw [reads, bind_ok (hear_eq page),
    bind_ok (show (get : Read Page) (hears page) = .ok (hears page, hears page) from rfl)]
  simp only [h, List.isEmpty_nil, ite_true]
  trivial

/-! ## Steps -/

theorem Fits.hears {page : Page} {s : State} {is : List Input} {k : Stack} {around : List Around}
    (h : Fits page s is k around) : Fits (hears page) s is k around := by
  obtain ⟨same, errors, stack, owed, around_, reached⟩ := h
  have fields : ∀ q : Page, (Meaning.hears q).errors = q.errors ∧ (Meaning.hears q).owed = q.owed ∧
      (Meaning.hears q).replaced = q.replaced := by
    intro q
    rw [hears_other q]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e, o, r⟩ := fields page
  refine ⟨?_, e ▸ errors, o ▸ stack, o ▸ owed, r ▸ around_, reached⟩
  have page_ : pageOf s is (Meaning.hears page) = pageOf s is page := by
    unfold pageOf
    rw [e, o, r]
  rw [hears_hears, page_]
  exact same

theorem reached_after {s : State} (h : ∃ p world, s = run p world) (used : List Input) :
    ∃ p world, after s used = run p world := by
  obtain ⟨p, world, rfl⟩ := h
  exact ⟨p, world ++ used, run_after p world used⟩

/-- Only a cancellation can be left to read where no input is left. -/
theorem Fits.over {page : Page} {s : State} {k : Stack} {around : List Around}
    (h : Fits page s [] k around) : (Meaning.hears page).left = [] := by
  rw [h.same]
  unfold pageOf
  rw [ahead_nil]
  rfl

theorem noInput : Pieces 0 := by
  intro p around page s is k short _ fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around p page fits.over)⟩
  | cons i is => simp at short

/-- From one place in the run to a later one, in the same piece. -/
structure Onward (page : Page) (s : State) (is : List Input) (k : Stack) (page' : Page)
    (s' : State) (is' : List Input) (k' : Stack) : Prop where
  used : ∃ used, is = used ++ is' ∧ s' = after s used
  grows : Grows page.replaced k page'.replaced k'

theorem Onward.lands {page page' page'' : Page} {s s' s'' : State} {is is' is'' : List Input}
    {k k' k'' : Stack} {around : List Around} {out : Out} (h : Onward page s is k page' s' is' k')
    (h' : Lands page' s' is' k' around out page'' s'' is'' k'') :
    Lands page s is k around out page'' s'' is'' k'' := by
  obtain ⟨⟨a, rfl, rfl⟩, grows⟩ := h
  obtain ⟨⟨b, rfl, rfl⟩, mode, fits, grows', allows⟩ := h'
  exact ⟨⟨a ++ b, (List.append_assoc ..).symm, (after_append s a b).symm⟩, mode, fits,
    grows_trans_ grows grows', allows⟩

/-- A step that records nothing leaves the page as it is. -/
theorem Fits.silent {page : Page} {s : State} {i : Input} {is : List Input} {k k' : Stack}
    {around around' : List Around} (h : Fits page s (i :: is) k around)
    (trace : (step i s).trace = (s.hear i.cancel).trace)
    (aborted : (step i s).aborted = (s.hear i.cancel).aborted)
    (fresh : (step i s).fresh = s.fresh) (noticed : (step i s).noticed = s.noticed)
    (errors : (step i s).errors = s.errors) (stack : (step i s).stack = fill page.owed k')
    (near : norm (surrounds page.replaced around') = norm (view none k')) :
    Fits page (step i s) is k' around' :=
  ⟨hears_silent h.same trace aborted fresh noticed, errors ▸ h.errors, stack, fresh ▸ h.owed,
    near, reached_after h.reached [i]⟩

/-- `part` runs a piece under a block of the library, or the whole run. The machine takes one more
step if JavaScript replaced an exit in it. -/
def PartFits : Prop := ∀ (inside : Read Out) inner page s is k, Shuts k →
  norm inner = norm (view none k) →
  Reaches inside { page with replaced := none } s is k inner →
  Stops (part inside page) ∨ ∃ out page' s' is', part inside page = .ok (out, page') ∧
    page'.replaced = page.replaced ∧
    Lands { page with replaced := none } s is k inner out { page' with replaced := none } s' is' k

end Cringle.Tracked.Meaning
