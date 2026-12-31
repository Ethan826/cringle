import ErrorAccounts
import LooksInTime
import ClaimsOfExits
/-! What one event may do to an error, for the first three parts of C4.

`isFair` puts the checks of `passesNoError`, `listsErrors` and `stopsStayInCleanup` at one event
into one. `Told` says that the trace so far passes them, and that the lists of the reader and of
the machine fit together. Most events touch no error (`Told.easy`). Then come the ones that do:
the library catches an error, notes it, throws one, or looks for a cancellation. -/
namespace Cringle.Tracked

/-- `passesNoError`, at one event. -/
def isPassed (before : Now) (e : Event) : Bool :=
  (match before.way, e with
    | .fails err .library, _ => isDue before err .library e
    | _, .raised _ (.cleanup ..) .library => false
    | .throws .., .release .. => false
    | .throws .., .left _ kind _ => !kind.isLibrarys
    | .throws no _, .clean _ kind _ =>
      !kind.isLibrarys || before.hasCaught no
    | .throws no _, .raised _ .endedEarly .library
    | .held no _, .raised _ .endedEarly .library => before.hasCaught no
    | .held .., .clean _ kind _ => kind.isLibrarys
    | .held .., .cancel _ | .held .., .noticed _ => true
    | .held .., _ => false
    | _, _ => true) &&
    match e with
    | .noticed no => !before.hasCaught no
    | _ => true

/-- `listsErrors`, at one event. -/
def isListed (before : Now) (e : Event) : Bool :=
  match e with
  | .settled primary errors =>
    let rest := match before.way with
      | .throws no _ => before.forget no
      | _ => before
    errors = rest.errors &&
      (!(before.exit matches some (.defect ..)) || some primary = before.exit)
  | _ => true

/-- `stopsStayInCleanup`, at one event. -/
def staysInside (before : Now) (e : Event) : Bool :=
  match e with
  | .stopped _ none => !isInCleanup before.layers
  | .stopped _ (some b) => !isInCleanup (before.layers.takeWhile (· ≠ .body b .recovery))
  | .raised _ .stopInCleanup .library => isInCleanup before.layers
  | _ => true

def isFair (before : Now) (e : Event) : Bool :=
  isPassed before e && (isListed before e && staysInside before e)

/-- The first three parts of C4 are one check at each event. -/
theorem follow_isFair (t : Trace) : follow (fun before e _ _ => isFair before e) t = true ↔
    passesNoError t = true ∧ listsErrors t = true ∧ stopsStayInCleanup t = true := by
  show follow (fun before e _ _ => isPassed before e && (isListed before e &&
    staysInside before e)) t = true ↔ _
  rw [follow_and (fun before e _ _ => isPassed before e)
      (fun before e _ _ => isListed before e && staysInside before e),
    follow_and (fun before e _ _ => isListed before e) (fun before e _ _ => staysInside before e),
    Bool.and_eq_true_iff, Bool.and_eq_true_iff]
  exact Iff.rfl

/-- No `CleanupError` is due. One is due only right after the end of a block. -/
def Now.isQuiet (now : Now) : Prop := ∀ err, now.way ≠ .fails err .library

/-- The trace is right so far, and the lists of errors fit together. `held` has the error that is
on its way and that the stack does not hold. -/
structure Told (s : State) (held : List (Nat × Err)) : Prop where
  fair : follow (fun before e _ _ => isFair before e) s.trace = true
  accounts : Accounts (read s.trace).errors s.errors (held ++ waitingIn s.stack) s.noticed

/-- No error is on its way out, and no `CleanupError` is due. -/
def Now.isEasy (now : Now) : Prop := now.isQuiet ∧ now.way.error = none

/-- Events that touch no error, whatever the reader knows. -/
def isEasyEvent : Event → Bool
  | .noticed _ | .raised .. | .settled .. | .stopped .. | .caught _ | .left .. => false
  | _ => true

theorem isPassed_easy {now : Now} (easy : now.isEasy) {e : Event}
    (notCaught : ∀ no, e ≠ .noticed no)
    (single : ∀ no v parts, e ≠ .raised no (.cleanup v parts) .library) :
    isPassed now e = true := by
  obtain ⟨quiet, none⟩ := easy
  refine Bool.and_eq_true_iff.mpr ⟨?_, by
    split <;> first | rfl | exact absurd rfl (notCaught _)⟩
  split <;> first
    | rfl
    | exact absurd (by assumption) (quiet _)
    | exact absurd rfl (single _ _ _)
    | simp_all [Way.error]

theorem easy_of_way {now : Now} {way : Way} (h : now.way = way)
    (is : way = .runs ∨ (∃ step, way = .waits step) ∨ ∃ x, way = .leaves x) : now.isEasy := by
  rcases is with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by simp [Now.isQuiet, h], by rw [h]; rfl⟩

theorem fair_of {now : Now} {e : Event} (passed : isPassed now e = true)
    (other : isListed now e = true ∧ staysInside now e = true := by exact ⟨rfl, rfl⟩) :
    isFair now e = true := by
  rw [isFair, passed, other.1, other.2]; rfl

namespace Told
variable {s : State} {held : List (Nat × Err)}

/-- The trace grows by one event that passes the check. -/
theorem event (h : Told s held) {e : Event} (fair : isFair ((read s.trace).before e) e = true)
    (same : ((read s.trace).react e).errors = (read s.trace).errors) :
    Told (s.emit [e]) held := by
  refine ⟨?_, ?_⟩
  · show follow _ (s.trace ++ [e]) = true
    rw [follow_snoc (fun before e _ => isFair before e), h.fair]
    exact fair
  · rw [read_emit]
    exact (show ([e].foldl Now.react (read s.trace)).errors = _ from same) ▸ h.accounts

/-- `Told` does not look at the mode, and at the stack only for the errors that wait in it. -/
theorem of (h : Told s held) {s' : State} {held' : List (Nat × Err)}
    (waits : (held ++ waitingIn s.stack).Perm (held' ++ waitingIn s'.stack))
    (trace : s'.trace = s.trace := by rfl) (errors : s'.errors = s.errors := by rfl)
    (noticed : s'.noticed = s.noticed := by rfl) : Told s' held' :=
  ⟨trace ▸ h.fair, by rw [trace, errors, noticed]; exact h.accounts.perm waits⟩

end Told

theorem run_errors (now : Now) : now.run.errors = now.errors := by
  unfold Now.run; split <;> rfl

theorem before_errors (now : Now) (e : Event) : (now.before e).errors = now.errors := by
  cases e <;> first | rfl | exact reachEnd_errors now

theorem look_errors {now : Now} (none : now.way.error = none) : now.look.errors = now.errors := by
  unfold Now.look; split <;> simp_all [Way.error]

theorem throw_errors (now : Now) (no : Nat) (e : Err) (by_ : By)
    (single : ∀ v parts, e = .cleanup v parts → by_ ≠ .library) :
    (now.throw no e by_).errors = now.errors := by
  unfold Now.throw
  split <;> (try split) <;> first | rfl | exact absurd rfl (single _ _ rfl)

theorem react_errors {now : Now} {e : Event} (is : isEasyEvent e = true)
    (none : (now.before e).way.error = none) : (now.react e).errors = now.errors := by
  refine Eq.trans ?_ (before_errors now e)
  unfold Now.react
  generalize now.before e = b at none
  cases e <;> first
    | rfl | exact run_errors _ | exact look_errors none
    | (rename_i reply; cases reply <;> rfl) | simp [isEasyEvent] at is

theorem Told.easy {s : State} {held : List (Nat × Err)} (h : Told s held) {e : Event}
    (easy : ((read s.trace).before e).isEasy) (is : isEasyEvent e = true) :
    Told (s.emit [e]) held :=
  h.event (fair_of (isPassed_easy easy (by rintro _ rfl; simp [isEasyEvent] at is)
    (by rintro _ _ _ rfl; simp [isEasyEvent] at is))
    (by cases e <;> first | exact ⟨rfl, rfl⟩ | simp [isEasyEvent] at is))
    (react_errors is easy.2)

/-! ## The library catches an error -/

/-- Another error that waits has another number. -/
theorem other_number {way : Way} {s : State} {no : Nat} (h : Mid s way [no]) :
    ∀ e ∈ waitingIn s.stack, e.1 ≠ no := by
  have once := h.tracks.once
  rw [List.singleton_append, List.nodup_cons, numbersIn_eq] at once
  rintro e m rfl
  exact once.1 (List.mem_map_of_mem m)

theorem noticed_errors (s : State) (no : Nat) : (s.notice no).errors = s.errors := by
  unfold State.notice; split <;> rfl

/-- The reader lists an error that is on its way, once the library has caught it. -/
theorem Told.hasCaught {s : State} {held : List (Nat × Err)} (h : Told s held) {e : Nat × Err}
    (waits : e ∈ held ++ waitingIn s.stack) (caught : e.1 ∈ s.noticed) :
    (read s.trace).hasCaught e.1 = true :=
  List.any_eq_true.mpr ⟨e, h.accounts.lists waits caught, by simp⟩

theorem Told.notice {s : State} {no : Nat} {e : Err} (h : Told s [(no, e)])
    (error : (read s.trace).way = .throws no e ∨ (read s.trace).way = .held no e)
    (other : ∀ e' ∈ waitingIn s.stack, e'.1 ≠ no) : Told (s.notice no) [(no, e)] := by
  unfold State.notice
  split
  · exact h
  · rename_i new
    have new : no ∉ s.noticed := by simpa using new
    have fresh : (read s.trace).hasCaught no = false := by
      refine Bool.eq_false_iff.mpr fun is => new ?_
      obtain ⟨e', m, same⟩ := List.any_eq_true.mp is
      have : e'.1 = no := by simpa using same
      exact this ▸ h.accounts.caught e' m
    refine ⟨?_, ?_⟩
    · show follow _ (s.trace ++ [.noticed no]) = true
      rw [follow_snoc (fun before e _ => isFair before e), h.fair]
      refine fair_of (now := read s.trace) ?_
      rcases error with way | way <;> simp [isPassed, way, fresh]
    · rw [read_emit]
      have reads : ([Event.noticed no].foldl Now.react (read s.trace)).errors =
          (read s.trace).errors ++ [(no, e)] := by
        rcases error with way | way <;>
          simp [Now.react, Now.before, Now.next, Now.notice, way]
      rw [reads]
      exact h.accounts.notice new other

theorem noted_errors (s : State) (es : List (Nat × Err)) :
    (s.note es).stack = s.stack ∧ (s.note es).fresh = s.fresh ∧
      (s.note es).aborted = s.aborted := by
  suffices ∀ s : State, (es.foldl (fun s e => s.notice e.1) s).stack = s.stack ∧
      (es.foldl (fun s e => s.notice e.1) s).fresh = s.fresh ∧
      (es.foldl (fun s e => s.notice e.1) s).aborted = s.aborted from this s
  induction es with
  | nil => simp
  | cons e es ih =>
    intro s
    simp [ih, State.stack_notice, State.aborted_notice, State.fresh_notice]

/-- An error on its way joins the errors of the exit. -/
theorem Told.note {s : State} {no : Nat} {e : Err} (h : Told s [(no, e)])
    (error : (read s.trace).way = .throws no e ∨ (read s.trace).way = .held no e)
    (other : ∀ e' ∈ waitingIn s.stack, e'.1 ≠ no) : Told (s.note [(no, e)]) [] := by
  have told := h.notice error other
  refine ⟨told.fair, ?_⟩
  have := told.accounts.note (errors := [(no, e)]) (by
    intro e' m
    obtain rfl := List.mem_singleton.mp m
    exact (State.noticed_notice s no).2)
  exact this

/-- Errors that a block kept join the errors of the exit. The library has caught them. -/
theorem Told.noteAll {s : State} {errors : List (Nat × Err)} (h : Told s errors)
    (caught : Caught s.noticed errors) : Told (s.note errors) [] := by
  have same : errors.foldl (fun s e => s.notice e.1) s = s := by
    clear h
    induction errors with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons, State.notice_caught (caught e (by simp))]
      exact ih fun e' m => caught e' (by simp [m])
  unfold State.note
  dsimp only
  rw [same]
  exact ⟨h.fair, h.accounts.note caught⟩

/-! ## An error is thrown -/

theorem throw_way (now : Now) (no : Nat) (e : Err) {by_ : By} (inRun : by_.endsRun = false) :
    (now.throw no e by_).way = .throws no e ∨ (now.throw no e by_).way = .held no e := by
  unfold Now.throw
  split
  · exact Bool.noConfusion inRun
  · exact Bool.noConfusion inRun
  · exact .inl rfl
  · split
    · exact .inr rfl
    · exact .inl rfl
  · exact .inl rfl

/-- The error has a new number, so the library has not caught it. -/
theorem Told.throw {s : State} {way : Way} {numbers : List Nat} (h : Told s [])
    (mid : Mid s way numbers) (e : Err) (by_ : By)
    (fair : isFair (read s.trace) (.raised s.fresh e by_) = true)
    (single : ∀ v parts, e = .cleanup v parts → by_ ≠ .library) :
    Told (s.throw e by_) [(s.fresh, e)] := by
  have told := h.event (e := .raised s.fresh e by_) fair
    ((throw_errors _ _ _ _ single).trans (run_errors _))
  exact ⟨told.fair, told.accounts.raise e fun m =>
    Nat.lt_irrefl _ (mid.tracks.usedBefore _ m)⟩

/-- The library reports that closed code may not go on. -/
theorem Told.report {s : State} {way : Way} (h : Told s []) (mid : Mid s way []) (x : Exit)
    (e : Err) (fair : isFair (read s.trace) (.raised s.fresh e .library) = true)
    (single : ∀ v parts, e ≠ .cleanup v parts) :
    Told ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) [] := by
  have told : Told ({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library])
      [(s.fresh, e)] := (h.throw mid e .library fair fun v p same => absurd same (single v p)).of
        (.refl _)
  refine (told.note ?_ ?_).of (.refl _)
  · rw [read_emit]
    exact throw_way _ _ _ (by simp)
  · rintro e' m same
    have := mid.tracks.used e'.1 (by
      rw [List.nil_append, numbersIn_eq]
      exact List.mem_map_of_mem m)
    exact Nat.lt_irrefl _ (same ▸ this)

/-! ## The runner looks, and blocks end -/

/-- Between two steps, `Told` holds with the error that the mode has. -/
def Mode.errors : Mode → List (Nat × Err)
  | .out o => o.errors
  | _ => []

def TellsAll (s : State) : Prop := Told s s.mode.errors

theorem isAbortOf_eq (e reason : Err) : isAbortOf e reason = isAbortBy reason e := rfl

/-- What is on its way passes a look, or it is the defect or the abort from now on. -/
theorem Told.look {s : State} {o : Out} (h : Told s o.errors) (passes : State.Passes s o) :
    TellsAll (s.look o) := by
  unfold State.look
  split
  · have easy := easy_of_way passes.1.at_.1 (.inl rfl)
    exact (h.easy (e := .seen) easy rfl).of (.refl _)
  · rename_i reason no e aborted _
    have mid : Mid s (.throws no e) [no] := passes
    have way := mid.at_.1
    have canceled := mid.canceled.trans aborted
    refine ⟨?_, ?_⟩
    · show follow _ (s.trace ++ [.seen]) = true
      rw [follow_snoc (fun before e _ => isFair before e), h.fair]
      refine fair_of (now := read s.trace) ?_
      simp [isPassed, way]
    · show Accounts (read (s.trace ++ [.seen])).errors s.errors _ s.noticed
      have reads : (read (s.trace ++ [.seen])).errors =
          (read s.trace).errors.filter (·.1 ≠ no) := by
        rw [read_snoc]
        simp [Now.react, Now.before, Now.next, Now.look, canceled, way, Now.forget]
      rw [reads]
      exact h.accounts.drop (gone := [(no, e)]) (by simp)
  · exact h.of (.refl _)

end Cringle.Tracked
