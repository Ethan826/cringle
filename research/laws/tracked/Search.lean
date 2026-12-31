import Announce
import ClaimsOfExits
import ClaimOfMeaning
import ClaimOfWorld
import Small
/-! A bounded search. It runs every small program on the machine and checks each
trace. A pass is evidence within the bounds, and no proof. -/
namespace Cringle.Tracked

/-- How the abort arrives: at a step of the machine, or at a step of the host,
which may then reject because of it. Or the runner fails where it takes a step. -/
inductive Moment
  | never | machine (n : Nat) | host (n : Nat) (rejects : Option Err) | breaks (n : Nat)
deriving Repr

def lastLine (t : Trace) : Nat :=
  t.reverse.findSome? (fun | .code n => some n | _ => none) |>.getD 0

/-- Runs a program until it settles, and answers its steps. With `values`, each step answers
with its own number. The second part is what the world did at each step of the machine. -/
def playWith (p : Prog) (moment : Moment) (fuel : Nat) (values : Bool) :
    State × Array Input := Id.run do
  let mut s := start p
  let mut world := #[]
  let mut steps := 0
  for n in [0:fuel] do
    if s.mode matches .settled then return (s, world)
    let mut cancel := none
    let mut reply := .ok 0
    let breaks := if moment matches .breaks _ then if let .breaks m := moment then
      if m = steps + 1 then some (.unreadable 0) else none else none else none
    if let .machine m := moment then if m = n then cancel := some reason
    if let .run (.code label) := s.mode then
      if haltLabel ≤ label && label < receivedLabel then cancel := some reason
    if s.mode matches .wait .. then
      steps := steps + 1
      if values then reply := .ok steps
      let line := lastLine s.trace
      if failLabel ≤ line && line < haltLabel then reply := .fail (.user (line - failLabel))
      if let .host m rejects := moment then
        if m = steps then
          cancel := some reason
          if let some e := rejects then
            if isFree s.stack && reply matches .ok _ then reply := .fail e
    s := step { cancel, reply, breaks } s
    world := world.push { cancel, reply, breaks }
  return (s, world)

def play (p : Prog) (moment : Moment) (fuel := 400) (values := false) : State :=
  (playWith p moment fuel values).1

/-- C0b for this run, and for the same program in a world with more variety. -/
def worldFaults (p : Prog) (inputs : Array Input) (most := inputs.size) : List String :=
  let world (n : Nat) := inputs[n]?.getD {}
  if recordsWorld p world most && recordsWorld p (varied world) most then [] else ["C0b"]

/-- The claims about a trace alone, each with its verdict. -/
def verdicts (t : Trace) : List (String × Bool) :=
  [("C1a", cleansInsideOut t && endsAfterBlock t && replacesAfterClose t),
    ("C1b", follow (fun before e _ _ => runsOnlyOpenCode .byPlainFinally before e) t),
    ("C1c", makesSense t && numbersOnce t), ("C2a", ownsAtOnce t), ("C2b", releasesInOrder t),
    ("C3", stopsWhenCanceled .byPlainFinally t && looksInTime t && awaitsSteps t),
    ("C4", passesNoError t && listsErrors t && stopsStayInCleanup t),
    ("C5", throwsRejections t && exitIsRight t)]

/-- The claims with a verdict of false, each once. -/
def faultsOf (verdicts : List (String × Bool)) : List String :=
  (verdicts.filterMap fun (name, holds) => if holds then none else some name).eraseDups

/-- Every claim that a run of this program can decide, with the balance of C2b. A finite
program has to end (C1e), and one that loops has to end after a cancellation (C1d). -/
def faultsIn (p : Prog) (s : State) (loops := false) : List String :=
  let t := s.trace
  let balanced := (opened t).all fun r => attempts r t + (held s.stack).count r = 1
  let ends := s.mode matches .settled
  faultsOf ([("C0", isRunOf (t.length + 200) p t), ("C1e", loops || ends)] ++ verdicts t ++
    [("C1d", !loops || ends || (canceledBy t).isNone), ("C2b", balanced)])

/-- The parts of the claims about programs that announce. The trace is one of `announced p`. -/
def announcedFaultsIn (t : Trace) : List String :=
  faultsOf [("C1a", startsCleanup t && finishesCleanup t), ("C4", reportsStops t),
    ("C5", endsWithValue t)]

/-- How many steps the machine takes without a cancellation. One that comes later
changes nothing. -/
def stepsOf (p : Prog) (most : Nat) : Nat :=
  (List.range most).find? (fun n => (play p .never n true).mode matches .settled) |>.getD most

/-- The search tries these. For a loop, it tries the first `most` steps. -/
def moments (p : Prog) (most : Nat) : List Moment :=
  let t := (play p .never most true).trace
  let steps := t.countP (· matches .began ..)
  .never :: (List.range (min most (stepsOf p most))).map .machine ++
    (List.range steps).flatMap fun n =>
      [.breaks (n + 1), .host (n + 1) (some reason), .host (n + 1) (some (.abortError reason))]

def search (g : Grammar) (limit : Nat) : IO Unit := do
  let mut runs := 0
  let mut bad := 0
  let mut claims : List String := []
  let programs := smallUpTo g limit
  for small in programs do
    let p := g.whole small
    let loops := small.hasLoop
    for moment in moments p (if loops then 40 else 400) do
      runs := runs + 1
      let (s, world) := playWith p moment (if loops then 160 else 400) true
      let faults := faultsIn p s loops ++ worldFaults p world
      if !faults.isEmpty then
        bad := bad + 1
        claims := claims ++ faults.filter (!claims.contains ·)
        if bad ≤ 1 then IO.println s!"{faults} {repr moment}\n{repr s.trace}"
  IO.println s!"{programs.length} programs, {runs} runs, {bad} faults {claims}"
  if bad > 0 || runs = 0 then throw (IO.userError "the search failed")

end Cringle.Tracked
