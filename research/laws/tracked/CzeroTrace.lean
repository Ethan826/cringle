import CzeroShape
import OwnsAtOnce
/-! What a step adds to the trace, and how the page follows a step. -/
namespace Cringle.Tracked.Meaning

theorem grows_start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    (by_ : By) : ∃ more, (s.start breaks opens by_).trace = s.trace ++ more := by
  unfold State.start
  split
  · exact (s.quiet_refuse _).grows.imp fun _ h => h.1
  · exact (s.quiet_look _).grows.imp fun _ h => h.1
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem grows_reserve (s : State) (next : Id → State)
    (h : ∀ id, ∃ more, (next id).trace = s.trace ++ more) :
    ∃ more, (s.reserve next).trace = s.trace ++ more := by
  unfold State.reserve
  dsimp only
  split
  · exact (s.quiet_refuse _).grows.imp fun _ h => h.1
  · exact h _
  · exact (s.quiet_unanswered).grows.imp fun _ h => h.1

theorem grows_begin (s : State) (breaks : Option Err) (p : Prog) :
    ∃ more, (s.begin breaks p).trace = s.trace ++ more := by
  cases p with
  | ret v => exact ⟨[], (List.append_nil _).symm⟩
  | code label => exact ⟨_, rfl⟩
  | raise e => exact ⟨_, rfl⟩
  | stop r => exact (s.quiet_stop _).grows.imp fun _ h => h.1
  | host => exact grows_start _ _ _ _
  | ask key v => exact (s.quiet_ask _ _).grows.imp fun _ h => h.1
  | acquire r => exact grows_reserve _ _ fun _ => grows_start _ _ _ _
  | finalizer c => exact grows_reserve _ _ fun _ => ⟨_, rfl⟩
  | bind | tryCatch | forever => exact ⟨[], (List.append_nil _).symm⟩
  | call | handle | recover | tryFinally | ensuring | «scoped» => exact ⟨_, rfl⟩

theorem grows_answer (s : State) (id : Id) (opens : Option (Id × (Val → Prog))) (r : Reply) :
    ∃ more, (s.answer id opens r).trace = s.trace ++ more := by
  have look (s' : State) (o : Out) (es : Trace) (h : s'.trace = s.trace ++ es) :
      ∃ more, (s'.look o).trace = s.trace ++ more := by
    obtain ⟨more, h', _⟩ := (s'.quiet_look o).grows
    exact ⟨es ++ more, by rw [h', h, List.append_assoc]⟩
  unfold State.answer
  split
  · exact ⟨[], (List.append_nil _).symm⟩
  · dsimp only
    split
    · exact look _ _ _ rfl
    · exact look _ _ [_, _] (by simp [State.emit]; exact ⟨rfl, rfl⟩)
  · dsimp only
    split
    · split
      · exact look _ _ _ rfl
      · exact look _ _ [_, _] (by simp [State.emit, State.throw]; exact ⟨rfl, rfl⟩)
    · exact ⟨[_, _], by simp [State.emit, State.throw]; exact ⟨rfl, rfl⟩⟩

theorem grows_hear (s : State) (c : Option Err) :
    ∃ more, (s.hear c).trace = s.trace ++ more := (s.quiet_hear c).grows.imp fun _ h => h.1

theorem grows_trans {a b c : State} (h : ∃ more, b.trace = a.trace ++ more)
    (h' : ∃ more, c.trace = b.trace ++ more) : ∃ more, c.trace = a.trace ++ more := by
  obtain ⟨x, h⟩ := h
  obtain ⟨y, h'⟩ := h'
  exact ⟨x ++ y, by rw [h', h, List.append_assoc]⟩

/-- A step never takes anything back from the trace. -/
theorem grows_step (i : Input) (s : State) : ∃ more, (step i s).trace = s.trace ++ more := by
  unfold step
  split
  · exact ⟨[], (List.append_nil _).symm⟩
  · split
    · exact grows_trans (grows_hear s i.cancel) ((State.quiet_look _ _).grows.imp fun _ h => h.1)
    · exact ⟨_, rfl⟩
  · exact grows_trans (grows_hear s i.cancel) (grows_begin _ _ _)
  · exact grows_trans (grows_hear s i.cancel) (grows_answer _ _ _ _)
  · refine grows_trans (grows_hear s i.cancel) ?_
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact (State.quiet_pass _ _ _).grows.imp fun _ h => h.1

theorem after_trace (is : List Input) : ∀ s : State,
    (after s is).trace = s.trace ++ ahead s is := by
  suffices ∀ s : State, ∃ more, (after s is).trace = s.trace ++ more by
    intro s
    obtain ⟨more, h⟩ := this s
    simp [ahead, h]
  induction is with
  | nil => exact fun s => ⟨[], (List.append_nil _).symm⟩
  | cons i is ih => exact fun s => grows_trans (grows_step i s) (ih (step i s))

theorem ahead_nil (s : State) : ahead s [] = [] := by simp [ahead, after]

theorem ahead_cons {s : State} {i : Input} {is : List Input} {new : Trace}
    (h : (step i s).trace = s.trace ++ new) : ahead s (i :: is) = new ++ ahead (step i s) is := by
  have whole := after_trace (i :: is) s
  have later := after_trace is (step i s)
  rw [h, List.append_assoc] at later
  exact List.append_cancel_left (whole.symm.trans later)

theorem hears_hears (page : Page) : hears (hears page) = hears page := by
  obtain ⟨left, fresh, canceled, errors, noticed, owed, replaced⟩ := page
  cases canceled with
  | some r => simp [hears]
  | none =>
    cases left with
    | nil => simp [hears]
    | cons e rest => cases e <;> simp [hears]

/-- `hear` changes only what is left and what is canceled. -/
theorem hears_other (page : Page) : hears page =
    { page with left := (hears page).left, canceled := (hears page).canceled } := by
  unfold hears
  split <;> rfl

/-- After a step that records nothing of its own, the same page still fits. -/
theorem hears_silent {s : State} {i : Input} {is : List Input} {page : Page}
    (same : hears page = hears (pageOf s (i :: is) page))
    (trace : (step i s).trace = (s.hear i.cancel).trace)
    (aborted : (step i s).aborted = (s.hear i.cancel).aborted)
    (fresh : (step i s).fresh = s.fresh) (noticed : (step i s).noticed = s.noticed) :
    hears page = hears (pageOf (step i s) is page) := by
  rw [same]
  unfold pageOf
  rw [fresh, noticed, aborted]
  cases h : s.aborted with
  | some r =>
    have heard : s.hear i.cancel = s := by unfold State.hear; rw [h]
    rw [heard] at trace ⊢
    rw [ahead_cons (new := []) (by simpa using trace), h]
    rfl
  | none =>
    cases c : i.cancel with
    | none =>
      have heard : s.hear none = s := by unfold State.hear; rw [h]
      rw [c, heard] at trace
      rw [ahead_cons (new := []) (by simpa using trace), heard, h]
      rfl
    | some r =>
      have heard : s.hear (some r) = { s with aborted := some r }.emit [.cancel r] := by
        unfold State.hear; rw [h]
      rw [c, heard] at trace
      rw [ahead_cons (new := [.cancel r]) trace, heard]
      simp [hears, State.emit]

/-- In a step that records an event, the reader hears first, and then that event is next. -/
theorem hears_event {s : State} {i : Input} {is : List Input} {page : Page} {e : Event}
    {es : Trace} (same : hears page = hears (pageOf s (i :: is) page))
    (trace : (step i s).trace = (s.hear i.cancel).trace ++ e :: es)
    (noise : ∀ r, e ≠ .cancel r) :
    hears page = { page with
      left := e :: es ++ ahead (step i s) is, fresh := s.fresh,
      canceled := (s.hear i.cancel).aborted, noticed := s.noticed } := by
  rw [same]
  unfold pageOf
  cases h : s.aborted with
  | some r =>
    have heard : s.hear i.cancel = s := by unfold State.hear; rw [h]
    rw [heard] at trace ⊢
    rw [ahead_cons trace]
    simp [hears, h]
  | none =>
    cases c : i.cancel with
    | none =>
      have heard : s.hear i.cancel = s := by unfold State.hear; rw [h, c]
      rw [heard] at trace
      rw [ahead_cons trace]
      have : s.hear none = s := by unfold State.hear; rw [h]
      rw [this, h]
      cases e <;> simp_all [hears]
    | some r =>
      have heard : s.hear (some r) = { s with aborted := some r }.emit [.cancel r] := by
        unfold State.hear; rw [h]
      rw [c, heard] at trace
      rw [ahead_cons (new := .cancel r :: e :: es) (by simpa [State.emit] using trace), heard]
      simp [hears, State.emit]

theorem run_after (p : Prog) (world used : List Input) :
    after (run p world) used = run p (world ++ used) := by
  simp [after, run, List.foldl_append]

theorem after_append (s : State) (a b : List Input) : after s (a ++ b) = after (after s a) b := by
  simp [after, List.foldl_append]

end Cringle.Tracked.Meaning
