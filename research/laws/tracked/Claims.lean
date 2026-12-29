import Announce
import Ending
import Flight
/-! The claims of docs/evidence.md, C1a to C2b, as propositions. C3 to C5
are in ClaimsOfExits.lean. C2a is proved in OwnsAtOnce.lean, and the others
are not. A claim is a check of a trace,
required of every run of every program, for every answer of the host and every
moment of cancellation. -/
namespace Cringle.Tracked

/-! ## C1a. An exit closes the program from the inside out -/

/-- Blocks clean up from the inside out and once each. A settled run has cleaned
up every block that it entered, and does nothing more. Cleanup in `ensuring` and
`scoped` goes on until it returns, throws or stops: a cancellation does not
interrupt it. -/
def cleansInsideOut (t : Trace) : Bool :=
  (layout t).isSome && atEach (fun past e future =>
    match e with
    | .seen => !isSheltered past
    | .settled .. => future.isEmpty
    | _ => true) t

/-- The code of a plain `finally` ends early only for a reason that happened in it,
outside any cleanup of the library in it: an error that nobody caught, which includes
a refused request and `endedEarly`, a stop that no recovery in it took, or a
cancellation. So it never ends early in silence. -/
def cutsForAReason : Trace → Bool :=
  atEach fun past e _ =>
    match e with
    | .left b .plain .cut => !atEach (fun before cause _ =>
        let layers := (layout before).getD []
        let inner := layers.takeWhile fun
          | .cleaning b' .plain _ => b' ≠ b
          | _ => true
        let isInside := inner.length < layers.length && inner.all fun
          | .cleaning _ kind _ => kind = .plain
          | _ => true
        !(isInside && match cause with
          | .raised no _ _ => !past.contains (.caught no)
          | .stopped _ to => to.all fun b' => !past.contains (.closed b')
          | .seen => true
          | _ => false)) past
    | _ => true

/-- Whether a closing program runs code here that cannot make requests: the plain
`finally` of a closing program, or a generator that goes on because JavaScript replaced
the close. The library's cleanup is not such a place. -/
def isRefusing (t : Trace) : Bool :=
  let place := ((layout t).getD []).findSome? fun
    | .cleaning _ .plain .closing => some true
    | .cleaning _ .scope _ | .cleaning _ .ensuring _ => some false
    | _ => none
  place.getD (isClosing t)

/-- In such a place, code after the first `ensuring`, `scoped` or recovery that recovers
does not run, and an error says so. -/
def endsAfterBlock : Trace → Bool :=
  atEach fun past e future =>
    -- A failed cleanup of the block, or a tag that threw, is recorded first.
    let isReported := match (future.take 4).filter (!· matches .noticed _) with
      | .raised _ .endedEarly .library :: _
      | .raised .. :: .raised _ .endedEarly .library :: _ => true
      | _ => false
    match e with
    | .left b .scope _ | .left b .ensuring _ =>
      isReported || wasClosing b past || !isRefusing (past ++ [e])
    | .closed _ => isReported || !isRefusing (past ++ [e])
    | _ => true
where wasClosing (b : Id) (past : Trace) : Bool :=
  past.contains (.clean b .scope .closing) || past.contains (.clean b .ensuring .closing)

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
  Always cleansInsideOut ∧ Always cutsForAReason ∧ Always endsAfterBlock ∧
    Always replacesAfterClose ∧ AlwaysAnnounced runsCleanup ∧ Ends

/-! ## C1b. While a program closes, no code outside its cleanup resumes -/

/-- The plain `finally` of a closing program in which this code was refused. If the exit
goes only up to a recovery inside that `finally`, the claim for that exit covers it. -/
def refusedIn (past : Trace) (layers : List Layer) : Option Id :=
  let near := layers.takeWhile fun
    | .cleaning _ .scope _ | .cleaning _ .ensuring _ => false
    | .body b .recovery => past.all fun
      | .stopped _ to => to ≠ some b
      | _ => true
    | _ => true
  near.reverse.findSome? fun
    | .cleaning b .plain .closing => some b
    | _ => none

/-- After a stop, up to its recovery, and after a cancellation or a failure of the runner,
only cleanup runs. If a plain `finally` jumps, or an error comes out of one and a `catch`
in the program takes it, only the generator with that jump or `catch` goes on, with what
it calls. After a refusal in a plain `finally`, the rest of that `finally` does not run. -/
def closesQuietly (may : Restart) : Trace → Bool :=
  atEach fun past e future =>
    let layers := (layout (past ++ [e])).getD []
    match e with
    | .stopped _ to => onlyCleanup may to layers future
    | .seen => onlyCleanup may none layers future
    | .raised _ _ .runner => onlyCleanup may none layers future
    | .raised _ err by_ =>
      match refusedIn past layers with
      | some b => !isRefusal err by_ || onlyCleanup may none layers
          (future.takeWhile fun | .left b' _ _ => b' ≠ b | _ => true)
      | none => true
    | _ => true

/-- An error is an exit too, until something takes it. On its way out it only ends blocks and
starts their cleanup. It ends at a `catch`, at the library, at a plain `finally` that drops
it, or at the end of the run (`flight`). So its caller goes on only through a `catch`, and
that holds for `CleanupError` too (rule 5). -/
def errorsLeave (t : Trace) : Bool := (landings t).all fun (_, _, landing) => landing ≠ .astray

def C1b : Prop := Always (closesQuietly .byPlainFinally) ∧ Always errorsLeave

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
    | .owned _ scope => nearestScope past = some scope
    | .release r scope =>
      (owes scope past).head? = some r &&
        match layout past with
        | some (.cleaning b .scope _ :: _) => b = scope
        | _ => false
    | .left scope .scope _ => owes scope past = []
    | .settled .. => (opened past).all (attempts · past = 1)
    | _ => true

/-- The resources whose release is still on the stack. -/
def held (k : Stack) : List Id :=
  k.flatMap fun
    | .guard _ _ owed | .cleaning _ _ owed _ _ => owed.filterMap (·.resource)
    | _ => []

/-- Attempts so far plus attempts still owed is one, for each opened resource. -/
def Balanced (s : State) : Prop :=
  releasesInOrder s.trace ∧ ∀ r ∈ opened s.trace, attempts r s.trace + (held s.stack).count r = 1

inductive Reachable : State → Prop
  | start p : Reachable (start p)
  | step {s} i : Reachable s → Reachable (step i s)

/-- An invariant of single steps, as in Voigt's theorem 3.6, but with a count of
attempts, so a failed release still counts. -/
def C2b : Prop :=
  (∀ p, Balanced (start p)) ∧ ∀ s i, Reachable s → Balanced s → Balanced (step i s)

end Cringle.Tracked
