import Claims
/-! The claims about cancellation and the exit, C3 to C5. Nothing here is proved. -/
namespace Cringle.Tracked

/-! ## C3. Once the runner sees a cancellation, only cleanup runs -/

/-- The end of the library's cleanup and the answer of a handler are checkpoints (rule 8).
So are the start and the end of a step, and the end of the program of a recovery. -/
def isCheckpoint : Event → Bool
  | .answered _ (.returned _) => true
  | .left _ .scope _ | .left _ .ensuring _ => true
  | _ => false

/-- After the runner saw a cancellation, only cleanup runs, with the exception of C1b.
It sees one that has arrived at the next checkpoint outside cleanup, and it starts no
step then. The end of a block is outside the cleanup of that block. If the caller cancels
before the run, no code of the program runs. Only a step in the library's cleanup gets a
signal that is never aborted (rule 9). -/
def stopsWhenCanceled (may : Restart) : Trace → Bool :=
  atEach fun past e future =>
    let after := past ++ [e]
    let mustLook := (canceledBy past).isSome && !isSheltered after && !isClosing after
    match e with
    | .cancel _ => past ≠ [] || future.head? = some .seen
    | .seen => onlyCleanup may none ((layout past).getD []) future
    | .began _ _ shielded => !mustLook && shielded = isSheltered past
    | .raised _ _ .runner => (canceledBy past).isNone
    -- A tag that threw, an error, or the owner of a new resource, is recorded first.
    | .ended _ (.fail _) => !mustLook ||
        (future.dropWhile (· matches .raised ..)).head? = some .seen
    | .ended _ (.ok _) => !mustLook || (future.dropWhile (· matches .owned ..)).head? = some .seen
    | .closed _ => !mustLook ||
        (match future with | .raised _ _ .code :: rest => rest | _ => future).head? = some .seen
    | _ => !(mustLook && isCheckpoint e) || future.head? = some .seen

/-- Nothing but a cancellation happens between the start of a step and its end. -/
def awaitsSteps : Trace → Bool :=
  atEach fun _ e future =>
    match e with
    | .began step .. =>
      match future.dropWhile (· matches .cancel _) with
      | [] => true
      | .ended step' _ :: _ => step' = step
      | _ => false
    | _ => true

/-- The claim as docs/evidence.md words it. It is false: see `Rejects`. -/
def C3AsWorded : Prop :=
  Always (stopsWhenCanceled .never) ∧ Always awaitsSteps

/-- Limit: the signal is only a flag of a step here. The model does not say whether the
work of a step obeys it.

The claim with the exception that C1b has, as Ethan decided (decision 50). -/
def C3 : Prop :=
  Always (stopsWhenCanceled .byPlainFinally) ∧ Always awaitsSteps

/-! ## C4. No error disappears, except in a plain `finally` -/

/-- The run ended as canceled, and this error is the abort (rule 9). -/
def isCancelledBy (err : Err) : Primary → Bool
  | .cancelled reason => isAbortBy reason err
  | _ => false

/-- An error was passing through a plain `finally` that threw, stopped, jumped,
returned or was canceled (rule 2). JavaScript itself drops that error. An error that
a `finally` throws and that nobody catches is not lost this way. -/
def lostInFinally (no : Nat) (t : Trace) : Bool :=
  t.any fun
    | .clean b .plain (.threw no') =>
      no = no' && (t.contains (.left b .plain .cut) || t.contains (.left b .plain .jumped))
    | _ => false

/-- This error arose in cleanup or while the program closed, or it was passing through a
plain `finally` in which the program began to close (F41). -/
def isCleanupError (no : Nat) (err : Err) : Trace → Bool :=
  fun t => !atEach (fun past e _ =>
    match e with
    | .raised no' err' _ => !(no = no' && err = err' && (isSheltered past || isClosing past))
    | .left b .plain _ => !(past.contains (.clean b .plain (.threw no)) && isClosing past
        && t.any fun | .raised no' err' _ => no = no' && err = err' | _ => false)
    | _ => true) t

/-- Whether the errors of this block's cleanup were thrown as one `CleanupError`. -/
def isThrownAsOne (block : Id) (t : Trace) : Bool :=
  !atEach (fun _ e future =>
    match e, future with
    | .left b _ _, .raised _ (.cleanup ..) .library :: _ => b ≠ block
    | _, _ => true) t

/-- The errors that the exit has to list: those of cleanup, and those that came out of a
program that already closed. The errors in a `CleanupError` are left out, since that error
stands for them, also after a `catch` settled it (rule 5). -/
def isListed (t : Trace) : Landing → Bool
  | .beside => true
  | .inCleanup block => !isThrownAsOne block t
  | _ => false

/-- When a run settles, each error that arose is the defect, is the abort that ended
the run, is a cleanup error of the exit, was caught, is part of a later `CleanupError`,
or was lost as above.

The list of the exit is exactly the errors of `isListed`, once each, in the order in which
the library caught them. The library notes an error at the moment when it catches it, and
`flight` reads that moment from the blocks: before the next release, before the end of the
block, and before the cleanup of a block that the error leaves. An error after which code
runs is for C1b to reject, and is not judged here. -/
def keepsErrors (t : Trace) : Bool :=
  let ends := landings t
  let listed := (noticed t).filterMap fun no => ends.findSome? fun (no', err, landing) =>
    if no = no' && isListed t landing then some (no, err) else none
  ends.all (·.2.2 ≠ .misdated) && atEach (fun past e _ =>
    match e with
    | .settled primary errors =>
      let isInLater no := past.any fun
        | .raised later (.cleanup _ parts) .library => no < later && parts.contains no
        | _ => false
      let isKept no err :=
        primary = .defect no err || isCancelledBy err primary
          || errors.contains (no, err) || past.contains (.caught no) || isInLater no
          || lostInFinally no past
      past.all (fun | .raised no err _ => isKept no err | _ => true)
        && errors.all (fun (no, err) => isCleanupError no err past && !past.contains (.caught no))
        && errors.filter (fun (no, err) => !ends.contains (no, err, .astray)) = listed
    | .clean _ .scope (.threw no) | .clean _ .ensuring (.threw no) => past.contains (.noticed no)
    | .noticed no => !past.contains e && past.any fun | .raised no' .. => no = no' | _ => false
    | _ => true) t
where noticed (t : Trace) : List Nat :=
  t.filterMap fun
    | .noticed no => some no
    | _ => none

/-- Rule 5, for a block that succeeded. If its cleanup failed, the next event throws
`CleanupError`, with the block's value and with exactly the errors of that cleanup, in the
order in which the library caught them. If the runner sees a cancellation instead, the exit
lists them. The library throws no other `CleanupError`. C1b says that the caller then goes
on only through a `catch`. -/
def failsAfterSuccess (t : Trace) : Bool :=
  let ends := landings t
  let partsOf block := (keepsErrors.noticed t).filter fun no =>
    ends.any fun (no', _, landing) => no = no' && landing = .inCleanup block
  atEach (fun past e future =>
    match e with
    | .left block kind _ =>
      let value := past.findSome? fun
        | .clean b _ (.returned v) => if b = block && kind ≠ .plain then some v else none
        | _ => none
      match future, value, partsOf block with
      | .raised _ (.cleanup v parts) .library :: _, some value, first :: rest =>
        v = value && parts = first :: rest
      | .raised _ (.cleanup ..) .library :: _, _, _ => false
      | .seen :: _, _, _ => true
      | _, some _, _ :: _ => false
      | _, _, _ => true
    | .raised _ (.cleanup ..) .library => (past.getLast? matches some (.left ..))
    | _ => true) t

/-- A stop reaches no recovery outside the library's cleanup. There it is an error (rule 3),
and nowhere else. `AlwaysAnnounced` adds that no stop is passed over in silence. -/
def stopsStayInCleanup : Trace → Bool :=
  atEach fun past e _ =>
    let hasCleanup (layers : List Layer) := layers.any fun
      | .cleaning _ kind _ => kind ≠ .plain
      | _ => false
    let layers := (layout past).getD []
    match e with
    | .stopped _ none => !hasCleanup layers
    | .stopped _ (some b) => !hasCleanup (layers.takeWhile (· ≠ .body b .recovery))
    | .raised _ .stopInCleanup .library => hasCleanup layers
    | _ => true

def C4 : Prop :=
  Always keepsErrors ∧ Always failsAfterSuccess ∧ Always stopsStayInCleanup ∧
    AlwaysAnnounced reportsStops

/-! ## C5. An abort is told apart from another rejection -/

/-- An error that is on its way out at the end of this trace: a step just threw it, or
the cleanup that it was passing through just ended. -/
def onItsWay (t : Trace) : Option (Nat × Err) :=
  match t.reverse with
  | .raised no err _ :: _ => some (no, err)
  | .left b kind .finished :: _ =>
    t.findSome? fun
      | .raised no err _ => if t.contains (.clean b kind (.threw no)) then some (no, err) else none
      | _ => none
  | _ => none

/-- A rejected step outside cleanup, after a cancellation, ends the run. In every other
case its error is thrown at the step. -/
def endsOrThrows : Trace → Bool :=
  atEach fun past e future =>
    match e with
    | .ended _ (.fail err) =>
      let throws := (onItsWay (future.take 1)).any (·.2 = err)
      match canceledBy past, isSheltered past with
      | some reason, false =>
        if isAbortBy reason err then future.head? = some .seen
        else future matches .raised _ _ _ :: .seen :: _ && throws
      | _, _ => throws && (future.drop 1).head? ≠ some .seen
    | _ => true

/-- An exit has a cause in the run. `Done` means that nothing closed the whole program. A
stop is the exit only if no recovery took it. `Cancelled` has the reason of the caller,
and the runner saw the abort, or the abort itself was thrown out of the program. A defect
was thrown and left the whole run, or the runner saw a cancellation while it was on its way.
It is not the abort, unless the runner itself failed. An error that a `catch`, a cleanup or
a plain `finally` ended is never the defect. `t` is the whole trace. -/
def hasCause (t past : Trace) : Primary → Bool
  | .done _ => past.all fun
    | .seen | .stopped _ none | .raised _ _ .runner => false
    | _ => true
  | .stopped reason => past.contains (.stopped reason none)
  | .cancelled reason => canceledBy past = some reason && past.any fun
    | .seen => true
    | .raised no err _ => isAbortBy reason err && landingOf no t = some .out
    | _ => false
  | .defect no err => landingOf no t = some .out && past.any fun
    | .raised no' err' by_ => no = no' && err = err' &&
      (by_ = .runner || (canceledBy past).all fun reason => !isAbortBy reason err)
    | _ => false

/-- What the exit is. A stop that no recovery takes stays the exit, whatever happens
later. If the runner sees a cancellation, the exit is `Cancelled`, unless an error is on
its way out that is neither the reason nor an `AbortError` caused by it. That error is
then the defect. So a stop whose recovery would have gone on ends as `Cancelled`. -/
def exitIsRight (t : Trace) : Bool :=
  t |> atEach fun past e future =>
    let endsAs primary := future.all fun
      | .settled primary' _ => primary' = primary
      | _ => true
    match e with
    | .settled primary _ => hasCause t past primary
    | .stopped reason none => endsAs (.stopped reason)
    | .raised no err .runner => endsAs (.defect no err)
    | .seen =>
      match canceledBy past, onItsWay past with
      | some reason, some (no, err) =>
        endsAs (if isAbortBy reason err then .cancelled reason else .defect no err)
      | some reason, none => endsAs (.cancelled reason)
      | none, _ => false
    | _ => true

/-- The last part says that a program which returned is `Done` with its value, also if the
caller canceled meanwhile. Returning is not a checkpoint (rule 8). -/
def C5 : Prop := Always endsOrThrows ∧ Always exitIsRight ∧ AlwaysAnnounced endsWithValue

end Cringle.Tracked
