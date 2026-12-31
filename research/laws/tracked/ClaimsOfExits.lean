import Claims
/-! The claims about cancellation and the exit, C3 to C5. C3 is proved in
LooksInTime.lean, C4 in NoErrorIsLost.lean and C5 in ExitIsRight.lean. -/
namespace Cringle.Tracked

/-! ## C3. Once the runner sees a cancellation, only cleanup runs, unless JavaScript replaces the
close -/

/-- The checkpoints of rule 8, except the start of a step, which `stopsWhenCanceled` checks by
itself: the end of a step, of a handler's clause, of a block's cleanup and of a recovery's
program. A clause may end with an answer or with an error. If it goes on closing, its end is no
checkpoint. If a block goes on closing, `stopsWhenCanceled` asks for no look at its end. -/
def isCheckpoint : Event → Bool
  | .ended .. | .closed _ | .answered _ (.returned _) | .answered _ (.threw _) => true
  | .left _ .scope _ | .left _ .ensuring _ => true
  | _ => false

/-- The events after a checkpoint, without the ones that are recorded first: the owner of a new
resource, the error of a step, and that of a tag that threw. -/
def afterRecords (checkpoint : Event) (future : Trace) : Trace :=
  match checkpoint, future with
  | .ended _ (.ok _), .owned .. :: rest | .ended _ (.fail _), .raised .. :: rest
  | .closed _, .raised _ _ .code :: rest => rest
  | _, _ => future

/-- The runner sees a cancellation that has arrived at the next checkpoint outside cleanup, and
starts no step then. If the caller cancels before the run, no code of the program runs. Once
the runner has seen it, no code outside cleanup runs, except as `may` allows: never, or once a plain
`finally` has made JavaScript replace the close. Only a step in cleanup gets a signal
that is never aborted (rule 9). -/
def stopsWhenCanceled (may : Restart) (t : Trace) : Bool :=
  (match t with
    | .cancel _ :: rest => rest.head? = some .seen
    | _ => true) &&
  follow (fun before e after future =>
    let mustLook (now : Now) :=
      now.canceled.isSome && canLook now.layers && !(now.way matches .leaves _)
    (!before.seen || runsOnlyOpenCode may before e) &&
      match e with
      | .began _ _ shielded => !mustLook before && shielded = !canLook before.layers
      | .raised _ _ .runner | .raised _ _ .unanswered => before.canceled.isNone
      | .cancel _ => before.way = .runs || future.head? ≠ some .seen
      | _ => !(isCheckpoint e && mustLook after) || (afterRecords e future).head? = some .seen) t

/-- The runner looks only while code runs, or right after a checkpoint. Between a throw and the
next checkpoint it does not look, so a `catch` there can still take the error. A checkpoint on
the error's way, such as the end of `scoped`, may come first. Then no `catch` outside gets it. -/
def looksInTime : Trace → Bool :=
  atEach fun past e _ =>
    -- The last event is a checkpoint, or only the record of one, such as a new owner.
    let isAfterCheckpoint := match past.reverse with
      | last :: earlier => isCheckpoint last || earlier.head?.any fun checkpoint =>
          isCheckpoint checkpoint && afterRecords checkpoint [last] = []
      | [] => false
    e ≠ .seen || (read past).way = .runs || isAfterCheckpoint

/-- Nothing but a cancellation happens between the start of a step and its end. -/
def awaitsSteps : Trace → Bool :=
  follow fun before e _ _ =>
    match before.way, e with
    | .waits step, .ended step' _ => step = step'
    | .waits _, .cancel _ => true
    | .waits _, _ => false
    | _, _ => true

/-- The claim as docs/evidence.md words it. It is false: see `Rejects`. -/
def C3AsWorded : Prop :=
  Always (stopsWhenCanceled .never) ∧ Always awaitsSteps

/-- Limit: the signal is only a flag of a step here. The model does not say whether the
work of a step obeys it.

The claim with the exception that C1b has, as Ethan decided (decision 50). -/
def C3 : Prop :=
  Always (stopsWhenCanceled .byPlainFinally) ∧ Always looksInTime ∧ Always awaitsSteps

/-! ## C4. No error disappears, except in a plain `finally`

An error is known by its number, so C4 needs `numbersOnce` of C1c. -/

/-- An error that is due has to come next: that of a rejected step, or a `CleanupError`. If the
runner looks here and the caller has canceled, it sees that instead. For a step, that takes the
abort itself, since any other error is thrown first (rule 9). -/
def isDue (now : Now) (e : Err) (by_ : By) (next : Event) : Bool :=
  let isAbort := now.canceled.any fun reason => by_ = .library || isAbortBy reason e
  if isAbort && canLook now.layers then next = .seen
  else match next with
    | .raised _ e' by' => e = e' && by_ = by'
    | _ => false

/-- How the run ends if it settles now. `Done` has a value that the trace does not show. -/
def Now.exit (now : Now) : Option Primary :=
  match now.way, now.canceled with
  | .throws no e, some reason =>
    some (if isAbortBy reason e then .cancelled reason else .defect no e)
  | .throws no e, none => some (.defect no e)
  | .leaves (.stop s _), _ => some (.stopped s)
  | .leaves (.cancelled reason), _ => some (.cancelled reason)
  | .leaves (.defect no e), _ => some (.defect no e)
  | _, _ => none

/-- An error on its way out is never passed over. The library catches it before the cleanup of a
block that it leaves, when a piece of cleanup is over, and before the program goes on closing.
It notes the error at that moment, once. If a cleanup failed after its block succeeded, the
next event throws `CleanupError`, with the block's value and those errors (rule 5). -/
def passesNoError : Trace → Bool :=
  follow fun before e _ _ =>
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

/-- The exit lists exactly the errors that the library has caught and that nothing else stands
for, in the order in which it caught them. An error that ends the run is the defect. -/
def listsErrors : Trace → Bool :=
  follow fun before e _ _ =>
    match e with
    | .settled primary errors =>
      let rest := match before.way with
        | .throws no _ => before.forget no
        | _ => before
      errors = rest.errors &&
        (!(before.exit matches some (.defect ..)) || some primary = before.exit)
    | _ => true

/-- A stop reaches no recovery outside the library's cleanup. There it is an error (rule 3),
and nowhere else. `AlwaysAnnounced` adds that no stop is passed over in silence. -/
def stopsStayInCleanup : Trace → Bool :=
  follow fun before e _ _ =>
    match e with
    | .stopped _ none => !isInCleanup before.layers
    | .stopped _ (some b) => !isInCleanup (before.layers.takeWhile (· ≠ .body b .recovery))
    | .raised _ .stopInCleanup .library => isInCleanup before.layers
    | _ => true

def C4 : Prop :=
  Always passesNoError ∧ Always listsErrors ∧ Always stopsStayInCleanup ∧
    AlwaysAnnounced reportsStops

/-! ## C5. An abort is told apart from another rejection -/

/-- The error of a rejected step is thrown at the step, unless it is the abort and the runner
looks here. Nothing else is said to come from the host. -/
def throwsRejections : Trace → Bool :=
  follow fun before e _ _ =>
    match before.way, e with
    | .fails err .host, _ => isDue before err .host e
    | _, .raised _ _ .host => false
    | _, _ => true

/-- The exit is what was on its way out at the end. `Done` means that nothing was. The runner
sees only a cancellation that has come. -/
def exitIsRight : Trace → Bool :=
  follow fun before e _ _ =>
    match e with
    | .settled (.done _) _ => before.way = .runs
    | .settled primary _ => before.exit = some primary
    | .seen => before.canceled.isSome
    | _ => true

/-- The last part says that a program which returned is `Done` with its value, also if the
caller canceled meanwhile, unless an exit was closing the program already. Returning is not a checkpoint (rule 8). -/
def C5 : Prop := Always throwsRejections ∧ Always exitIsRight ∧ AlwaysAnnounced endsWithValue

end Cringle.Tracked
