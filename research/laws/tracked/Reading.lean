import Program
/-! How to read a trace. Nothing here knows the machine, so the claims can also judge a
trace that another program recorded.

One reader goes through the events once, from left to right. Before each event it knows
where the run stands (`Now`): what is under way, and which blocks are open. Most claims are
a question about one event and that state. -/
namespace Cringle.Tracked

/-- Holds if `p past event future` holds at every event. -/
def atEach (p : Trace → Event → Trace → Bool) (t : Trace) : Bool :=
  (List.range t.length).all fun i =>
    match t.drop i with
    | [] => true
    | e :: future => p (t.take i) e future

deriving instance DecidableEq, Repr for Exit, Out

/-- What is under way. -/
inductive Way
  /-- Code runs. It may be the program's, a clause's or a cleanup's. -/
  | runs
  /-- The runner waits for this step. -/
  | waits (step : Id)
  /-- This error has to be thrown next: a step was rejected, or a cleanup failed after its
  block had succeeded (rules 4 and 5). -/
  | fails (e : Err) (by_ : By)
  /-- This error is on its way out, and a `catch` may take it. -/
  | throws (no : Nat) (e : Err)
  /-- The library has just caught this error, so no `catch` can take it here. -/
  | held (no : Nat) (e : Err)
  /-- This exit closes the program. -/
  | leaves (x : Exit)
deriving DecidableEq, Repr

/-- What is open, or what stays closed. -/
inductive Layer
  | body (block : Id) (kind : Kind)
  /-- The block cleans up, and `out` goes on after that. `failed` has the errors that came
  out of its cleanup so far. -/
  | cleaning (block : Id) (kind : Kind) (out : Out) (failed : List Nat)
  /-- A clause runs for the program below it. -/
  | clause (handler : Id)
  /-- This exit closed the code of the next layer for good. The code above goes on only
  because JavaScript replaced the close (rule 1). -/
  | closed (x : Exit)
  /-- The same for the code that called the generator above. An error still passes it. -/
  | closedCaller (x : Exit)
deriving DecidableEq, Repr

/-- Where the run stands between two events. -/
structure Now where
  way : Way := .runs
  /-- The open layers, innermost first. -/
  layers : List Layer := []
  /-- The errors that the library has caught, oldest first, without those that a `catch`
  took, that JavaScript dropped or that a `CleanupError` stands for. -/
  errors : List (Nat × Err) := []
  canceled : Option Err := none
  /-- The runner has seen the cancellation. -/
  seen : Bool := false
deriving DecidableEq, Repr

/-- Rule 9: the reason, or an `AbortError` that it caused. -/
def isAbortBy (reason err : Err) : Bool := err = reason || err = .abortError reason

/-- The two reports that a closing program was not allowed to go on. Only the library's
own count. A program may throw an equal value (see `By`). -/
def isRefusal (e : Err) (by_ : By) : Bool := by_ = .library && (e = .refused || e = .endedEarly)

def Kind.isLibrarys : Kind → Bool
  | .scope | .ensuring => true
  | _ => false

/-- The exit that closes the code which runs now, if one does. A request is refused there
(rule 2). In the library's cleanup a request gets its answer. -/
def closedBy : List Layer → Option Exit
  | .closed x :: _ | .cleaning _ .plain (.leave x) _ :: _ => some x
  | .cleaning _ .scope _ _ :: _ | .cleaning _ .ensuring _ _ :: _ | [] => none
  | _ :: rest => closedBy rest

/-- Whether the library's cleanup runs here. -/
def isInCleanup (layers : List Layer) : Bool := layers.any fun
  | .cleaning _ kind _ _ => kind.isLibrarys
  | _ => false

/-- Whether the runner looks for a cancellation here: in no cleanup of the library, and in
nothing that is closed. -/
def canLook (layers : List Layer) : Bool := !isInCleanup layers && layers.all fun
  | .closed _ | .cleaning _ .plain (.leave _) _ => false
  | _ => true

/-- JavaScript replaced a close by a throw or a jump. The code goes on up to the end of its
generator. Each caller stays closed, up to the nearest block of the library (rule 1). -/
def closeCallers (x : Exit) : List Layer → List Layer
  | .closed y :: rest => .closed y :: rest
  | .body b .generator :: .closedCaller y :: rest =>
    .body b .generator :: .closedCaller y :: rest
  | .body b .generator :: rest => .body b .generator :: .closedCaller x :: closeCallers x rest
  | .body b .plain :: rest => .body b .plain :: closeCallers x rest
  | .cleaning b .plain out failed :: rest => .cleaning b .plain out failed :: closeCallers x rest
  | layers => .closed x :: layers

/-- What goes on when a cleanup is over. -/
def Way.after : Out → Way
  | .value _ => .runs
  | .thrown no e => .throws no e
  | .leave x => .leaves x

/-- What a cleanup keeps for later. The value is only in the event. -/
def Way.out (value : Val) : Way → Out
  | .throws no e | .held no e => .thrown no e
  | .leaves x => .leave x
  | _ => .value value

/-- The error that is on its way out. -/
def Way.error : Way → Option Id
  | .throws no _ | .held no _ => some no
  | _ => none

/-- The recovery that this exit goes to. -/
def Way.recovery : Way → Option Id
  | .leaves (.stop _ to) => to
  | _ => none

namespace Now

/-- Something else accounts for this error from now on. -/
def forget (now : Now) (no : Nat) : Now := { now with errors := now.errors.filter (·.1 ≠ no) }

def hasCaught (now : Now) (no : Nat) : Bool := now.errors.any (·.1 = no)

/-- Code has reached the end of its layer. Closed code goes on closing. An error that the
library has caught stays with the block whose cleanup threw it, or beside the exit. -/
def reachEnd (now : Now) : Now :=
  let isLoose := match now.way with
    | .throws no _ => !now.hasCaught no
    | _ => false
  match now.layers, now.way with
  | .closed x :: rest, _ =>
    if isLoose then now
    else { now with way := .leaves x, layers := rest.dropWhile (· matches .closed _) }
  | .cleaning b kind out failed :: rest, .throws no _
  | .cleaning b kind out failed :: rest, .held no _ =>
    if isLoose || !kind.isLibrarys then now
    else { now with way := .runs, layers := .cleaning b kind out (failed ++ [no]) :: rest }
  | _, _ => now

/-- The innermost block ends. -/
def leave (now : Now) (how : Ending) : Now :=
  match now.layers with
  | .body _ .generator :: .closedCaller x :: rest =>
    { now with layers := rest, way := if now.way matches .throws .. then now.way else .leaves x }
  | .cleaning _ .plain out _ :: rest =>
    match how, out, now.way with
    | .finished, _, _ => { now with layers := rest, way := .after out }
    | _, .thrown no _, _ => { now with layers := rest }.forget no
    | _, .leave _, .leaves _ => { now with layers := rest }
    | _, .leave x, _ => { now with layers := closeCallers x rest }
    | _, _, _ => { now with layers := rest }
  | .cleaning _ _ (.value v) (first :: more) :: rest =>
    { now with layers := rest, way := .fails (.cleanup v (first :: more)) .library }
  | .cleaning _ _ out _ :: rest => { now with layers := rest, way := .after out }
  | layers => { now with layers := layers.tail }

/-- The runner saw the cancellation. An error on its way is the defect, unless it is the
abort (rule 9). -/
def look (now : Now) : Now :=
  match now.canceled, now.way with
  | some reason, .throws no e | some reason, .held no e =>
    { now with
      seen := true
      way := .leaves (if isAbortBy reason e then .cancelled reason else .defect no e) }.forget no
  | some reason, _ => { now with seen := true, way := .leaves (.cancelled reason) }
  | none, _ => now

def throw (now : Now) (no : Nat) (e : Err) (by_ : By) : Now :=
  match by_, e, closedBy now.layers with
  | .runner, _, _ | .unanswered, _, _ => { now with way := .leaves (.defect no e) }
  | .library, .cleanup _ parts, _ =>
    { now with way := .throws no e, errors := now.errors.filter (!parts.contains ·.1) }
  | _, _, some x =>
    if isRefusal e by_ then { now with way := .held no e, layers := .closed x :: now.layers }
    else { now with way := .throws no e }
  | _, _, none => { now with way := .throws no e }

/-- The library catches the error that is on its way. -/
def notice (now : Now) (no : Nat) : Now :=
  match now.way with
  | .throws _ e | .held _ e => { now with errors := now.errors ++ [(no, e)], way := .held no e }
  | _ => now

/-- Code runs. If an exit is still going on, this code is closed by it (C1b rejects that). -/
def run (now : Now) : Now :=
  match now.way with
  | .leaves x => { now with way := .runs, layers := .closed x :: now.layers }
  | _ => { now with way := .runs }

/-- One event. The reader believes what the trace shows, also where a claim rejects it. -/
def next (now : Now) : Event → Now
  | .start | .owned .. | .settled .. => now
  | .code _ => now.run
  | .cancel reason => { now with canceled := now.canceled <|> some reason }
  | .seen => now.look
  | .began step .. => { now.run with way := .waits step }
  | .ended _ (.fail e) => { now with way := .fails e .host }
  | .ended .. => { now with way := .runs }
  | .enter b kind => { now.run with layers := .body b kind :: now.run.layers }
  | .asked h => { now.run with layers := .clause h :: now.run.layers }
  | .stopped s to => { now with way := .leaves (.stop s to) }
  | .raised no e by_ => now.run.throw no e by_
  | .noticed no => now.notice no
  | .caught no => { now with way := .runs }.forget no
  | .release .. => { now with way := .runs }
  | .clean b kind why =>
    let value := match why with
      | .returned v => v
      | _ => 0
    { now with
      way := .runs
      layers := .cleaning b kind (now.way.out value) [] :: now.layers.tail }
  | .left _ _ how => now.leave how
  | .answered .. => { now with layers := now.layers.tail }
  | .closed _ => { now with way := .runs, layers := now.layers.tail }

/-- Where the run stands when this event comes. Some events show that code before them has
reached the end of its layer. -/
def before (now : Now) : Event → Now
  | .clean .. | .left .. | .release .. | .answered .. | .closed _ | .settled .. => now.reachEnd
  | _ => now

end Now

/-- Reads a trace from the start, and asks `check` at each event. It gets the state before the
event, the state after it, and the events that follow. -/
def follow (check : Now → Event → Now → Trace → Bool) (t : Trace) (now : Now := {}) : Bool :=
  match t with
  | [] => true
  | e :: future =>
    let before := now.before e
    let after := before.next e
    check before e after future && follow check future after

/-- Where the run stands at the end of this trace. -/
def read (t : Trace) : Now := t.foldl (fun now e => (now.before e).next e) {}

/-- What the code that runs now can see. A clause does not see the layers of the program
that asked, down to its own handler. -/
def visible (hidden : Option Id) : List Layer → List Layer
  | [] => []
  | layer :: rest =>
    match layer, hidden with
    | .clause h, none => visible (some h) rest
    | .body h .handler, some h' => visible (if h = h' then none else hidden) rest
    | _, some _ => visible hidden rest
    | _, none => layer :: visible none rest

/-- The scope that owns what is opened now. -/
def nearestScope (layers : List Layer) : Option Id :=
  (visible none layers).findSome? fun
    | .body b .scope => some b
    | _ => none

/-- What a scope still has to release, newest first. -/
def owes (scope : Id) (t : Trace) : List Id :=
  t.foldl (fun owed e =>
    match e with
    | .owned r b => if b = scope then r :: owed else owed
    | .release r _ => owed.erase r
    | _ => owed) []

def attempts (r : Id) (t : Trace) : Nat :=
  t.countP fun
    | .release r' _ => r = r'
    | _ => false

def opened (t : Trace) : List Id :=
  t.filterMap fun
    | .owned r _ => some r
    | _ => none

def canceledBy (t : Trace) : Option Err :=
  t.findSome? fun
    | .cancel reason => some reason
    | _ => none

end Cringle.Tracked
