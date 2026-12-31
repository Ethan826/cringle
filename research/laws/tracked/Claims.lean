import Announce
import Ending
/-! The claims of docs/evidence.md, C1a to C2b, as propositions. C3 to C5
are in ClaimsOfExits.lean, and C1d and C1e in Ending.lean. The ones here
are proved: C1a in InsideOut.lean, C1b in ClosesQuietly.lean, C1c in
MakesSense.lean, C2a in OwnsAtOnce.lean and C2b in Balance.lean. A claim is
required of every run of every program, for every answer of the host and every
moment of cancellation. It checks the trace, and C2b also counts the releases
that are still on the stack. -/
namespace Cringle.Tracked

/-! ## C1a. An exit closes the program from the inside out -/

/-- Blocks clean up from the inside out and once each. A settled run has ended every block that
it entered, and does nothing more. Only a plain `finally` may end early: a cancellation does
not interrupt other cleanup. -/
def cleansInsideOut : Trace → Bool :=
  follow fun before e _ future =>
    match e, before.layers with
    | .clean b kind _, .body b' kind' :: _ => b = b' && kind = kind' && kind.cleans
    | .left b kind how, .body b' kind' :: _ =>
      b = b' && kind = kind' && !kind.cleans && how = .finished
    | .left b kind how, .cleaning b' kind' _ _ :: _ =>
      b = b' && kind = kind' && (how = .finished || kind = .plain)
    | .closed b, .body b' .recovery :: _ => b = b'
    | .answered h _, .clause h' :: _ => h = h'
    | .settled .., [] => future.isEmpty
    | .clean .., _ | .left .., _ | .closed _, _ | .answered .., _ | .settled .., _ => false
    | .seen, layers => canLook layers
    | _, _ => true

/-- In a closing `finally`, code after the first `ensuring`, `scoped` or recovery that recovers
does not run, and an error says so (rule 2). -/
def endsAfterBlock : Trace → Bool :=
  follow fun _ e after future =>
    -- A failed cleanup of the block, or a tag that threw, is recorded first.
    let isReported := match (future.take 4).filter (!· matches .noticed _) with
      | .raised _ .endedEarly .library :: _
      | .raised .. :: .raised _ .endedEarly .library :: _ => true
      | _ => false
    match e with
    | .left _ .scope _ | .left _ .ensuring _ | .closed _ =>
      isReported || (after.way matches .leaves _) || (closedBy after.layers).isNone
    | _ => true

/-- When the program of a recovery has closed, one of these follows at once: its replacement,
the error of a tag that could not be read, the report that the `finally` of a closing program
ends here, or a cancellation. So the code after the recovery does not simply go on. -/
def replacesAfterClose : Trace → Bool :=
  atEach fun _ e future =>
    match e with
    | .closed _ =>
      match future with
      | .enter _ .replacement :: _ | .raised _ _ .code :: _ | .raised _ .endedEarly .library :: _
      | .seen :: _ => true
      | _ => false
    | _ => true

/-- Limits: the runner fails only where it takes a step outside cleanup (F21). A failure
while the program already closes is outside the model, so nothing is claimed about it.
So are the stack limit of rule 11 and the state of `handleWith`. -/
def C1a : Prop :=
  Always cleansInsideOut ∧ Always endsAfterBlock ∧ Always replacesAfterClose ∧
    AlwaysAnnounced startsCleanup ∧ AlwaysAnnounced finishesCleanup

/-! ## C1b. While a program closes, no code outside its cleanup resumes -/

/-- How code outside cleanup may come back while a program closes. -/
inductive Restart
  | never
  /-- JavaScript replaced the close: a plain `finally` jumped, or it threw and a `catch` took
  the error. -/
  | byPlainFinally
deriving DecidableEq

/-- Whether the code that runs now goes on only because JavaScript replaced a close. -/
def isRestarted (layers : List Layer) : Bool :=
  layers.find? (· matches .cleaning .. | .closed _ | .closedCaller _)
    matches some (.closed _) | some (.closedCaller _)

/-- Code runs only while nothing is on its way out: neither an exit nor an error. A `catch`
takes only an error that is on its way. A request that would leave closed code is refused, and
a refusal happens nowhere else (rules 1 and 2). An error does not leave closed code either: the
library catches it at the end of that code (F39, F42). A stop does not pass the recovery that it
chose. -/
def runsOnlyOpenCode (may : Restart) (before : Now) (e : Event) : Bool :=
  let isRunning := before.way = .runs && (may = .byPlainFinally || !isRestarted before.layers)
  -- The code asks for something of this open layer. Nothing closed may lie between the two.
  let reaches (layer : Layer) :=
    isRunning && before.layers.contains layer &&
      (closedBy (before.layers.takeWhile (· ≠ layer))).isNone
  let isStuck := before.layers.head? matches some (.closed _)
  match e with
  | .start | .code _ | .enter .. => isRunning
  | .began .. | .stopped _ none => isRunning && (closedBy before.layers).isNone
  | .asked h => reaches (.body h .handler)
  | .owned _ scope => reaches (.body scope .scope)
  | .stopped _ (some b) => reaches (.body b .recovery)
  | .caught _ => (before.way matches .throws ..)
  | .raised _ _ .runner | .raised _ _ .unanswered => isRunning && canLook before.layers
  | .raised _ .endedEarly .library => (closedBy before.layers).isSome
  | .raised _ .refused .library => isRunning && (closedBy before.layers).isSome
  | .raised _ err by_ => isRunning || before.way = .fails err by_
  | .seen => !(before.way matches .leaves _)
  | .left b .. => before.way.recovery ≠ some b && !isStuck
  | .clean .. | .answered .. | .closed _ | .settled .. => !isStuck
  | _ => true

/-- An exit goes on until its recovery or the end of the run, and an error until something takes
it. JavaScript may replace a close. Then only the generator with the jump or the `catch` goes
on, and `Now.next` marks each of its callers as closed. -/
def C1b : Prop := Always (follow fun before e _ _ => runsOnlyOpenCode .byPlainFinally before e)

/-! ## C1c. A trace makes sense -/

/-- Each event says truly what came before it.
* A step ends once, after it began.
* A cleanup or a clause that says `returned`, `threw` or `closing` follows a return, that error
  or an exit that still goes on.
* A plain `finally` ends early if and only if an error or an exit left it.
* An error is caught or noticed while it is on its way, so once and after its throw.
* The program of a recovery has closed only if a stop chose that recovery. -/
def makesSense : Trace → Bool :=
  follow fun before e _ _ =>
    let isTrue : Why → Bool
      | .returned _ => before.way = .runs
      | .threw no => before.way.error = some no
      | .closing => (before.way matches .leaves _)
    match e with
    | .ended step _ => before.way = .waits step
    | .clean _ _ why | .answered _ why => isTrue why
    | .left _ .plain how => how = .cut ↔ before.way ≠ .runs
    | .caught no | .noticed no => isTrue (.threw no)
    | .closed b => before.way.recovery = some b
    | _ => true

/-- A step that starts, a block that opens and an error that is thrown never take the number of an
earlier one of these three. An error that is thrown again gets a new number. No resource gets an
owner twice. A cleanup from `addFinalizer` may share a number with one of the three here. -/
def numbersOnce : Trace → Bool :=
  atEach fun past e _ =>
    let isNew (n : Id) := !past.any fun
      | .began n' .. | .enter n' _ | .raised n' .. => n = n'
      | _ => false
    match e with
    | .began n .. | .enter n _ | .raised n .. => isNew n
    | .owned r _ => !(opened past).contains r
    | _ => true

def C1c : Prop := Always makesSense ∧ Always numbersOnce

/-! ## C2a. A cancellation cannot come between an open and its release -/

/-- When an open has succeeded, the very next event makes a scope its owner. No
run can be observed between the two. -/
def ownsAtOnce : Trace → Bool :=
  atEach fun past e future =>
    match e with
    | .ended step (.ok _) =>
      !past.any (fun | .began step' true _ => step' = step | _ => false) ||
        match future with
        | .owned resource _ :: _ => resource = step
        | _ => false
    | _ => true

def C2a : Prop := Always ownsAtOnce

/-! ## C2b. One release attempt for each resource, in the right order -/

/-- The nearest scope owns a resource. A scope releases while it cleans up,
newest first. When it ends it owes nothing. -/
def releasesInOrder : Trace → Bool :=
  atEach fun past e _ =>
    match e with
    | .owned _ scope => nearestScope (read past).layers = some scope
    | .release r scope =>
      (owes scope past).head? = some r &&
        match (read past).layers with
        | .cleaning b .scope _ _ :: _ => b = scope
        | _ => false
    | .left scope .scope _ => owes scope past = []
    | .settled .. => (opened past).all (attempts · past = 1)
    | _ => true

/-- The resources whose release is still on the stack of the machine. -/
def held (k : Stack) : List Id :=
  k.flatMap fun
    | .guard _ _ owed | .cleaning _ _ owed _ _ => owed.filterMap (·.resource)
    | _ => []

/-- For each opened resource, the attempts so far and the attempts still owed are one. A failed
release still counts, unlike in Voigt's theorem 3.6. -/
def Balanced (s : State) : Prop :=
  releasesInOrder s.trace ∧
    ∀ r ∈ opened s.trace, attempts r s.trace + (held s.stack).count r = 1

/-- At every moment of every run, so also in one that never ends. -/
def C2b : Prop := ∀ (p : Prog) (world : List Input), Balanced (run p world)

end Cringle.Tracked
