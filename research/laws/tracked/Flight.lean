import Reading
/-! Where each error goes, from its throw to the place that takes it. The events after a
throw say that, so the claims need not trust what the library wrote down about it. -/
namespace Cringle.Tracked

/-- Where an error ended. -/
inductive Landing
  /-- The trace ends first. -/
  | flying
  /-- Something ran that an error does not run on its way out. -/
  | astray
  /-- The library had the error, and wrote that down at another moment. -/
  | misdated
  /-- A `catch` of the program took it. -/
  | caught
  /-- JavaScript dropped it, since a plain `finally` on its way did not reach its end. -/
  | dropped
  /-- It came out of a piece of cleanup of this block of the library. -/
  | inCleanup (block : Id)
  /-- It came out of code in a program that already closes, or was such code's refusal. -/
  | beside
  /-- It left the whole run, or the runner saw a cancellation while it was on its way. -/
  | out
deriving DecidableEq, Repr

/-- Follows the error `no` through the events after its throw. On its way out, an error only
ends blocks, starts their cleanup, or meets a `catch`.

The library catches it at one of these places: a block of the library starts its cleanup, a
piece of such cleanup is over, or the program was closing already. `.noticed` must be there
by then, and not before.

`layers` are the open blocks. `inside` is a block on its way whose cleanup runs now. `held`
says that the library has just caught the error, and has not thrown it again. -/
def flight (no : Nat) (whole : Trace) (now : Nat) (layers : List Layer)
    (inside : Option Id := none) (held := false) : Trace → Landing
  | [] => .flying
  | e :: future =>
    let go (inside : Option Id := none) (held := held) :=
      flight no whole (now + 1) ((place layers e).getD layers) inside held future
    let past := whole.take now
    let isNoticed := past.contains (.noticed no)
    let asCaught (landing : Landing) : Landing := if isNoticed then landing else .misdated
    let ifClosing (landing : Landing) : Landing := if isClosing past then landing else .astray
    match inside, e with
    | some b, .left b' _ how =>
      if b ≠ b' then go inside else if how = .finished then go else .dropped
    | some _, _ => go inside
    | none, .cancel _ => go
    | none, .noticed no' => if no = no' then go none true else .misdated
    | none, .caught no' => if no ≠ no' then .astray else if held then .misdated else .caught
    | none, .clean b kind (.threw no') =>
      if no ≠ no' then .astray
      else if kind = .plain then if held then .misdated else go (some b)
      else if isNoticed then go (some b) false else .misdated
    | none, .answered _ (.threw no') =>
      if no ≠ no' then .astray else if held then .misdated else go
    | none, .release .. =>
      match layers with
      | .cleaning b .scope _ :: _ => asCaught (.inCleanup b)
      | _ => .astray
    | none, .left _ _ how =>
      match layers with
      | .cleaning _ .plain _ :: _ => if how = .cut then go else .astray
      | .cleaning b _ _ :: _ => asCaught (.inCleanup b)
      | _ => if held && !isClosing past then .misdated else go
    | none, .clean _ _ .closing | none, .closed _ | none, .answered _ .closing
    | none, .raised _ .endedEarly .library => ifClosing (asCaught .beside)
    | none, .settled .. =>
      if isClosing past then asCaught .beside else if held then .misdated else .out
    | none, .seen => if held then .misdated else .out
    | _, _ => .astray

/-- Every error of the run, with the place where it ended. A failure of the runner ends the
run at once. -/
def landings (t : Trace) : List (Nat × Err × Landing) :=
  (List.range t.length).filterMap fun i =>
    match t.drop i with
    | .raised no err .runner :: _ => some (no, err, .out)
    | .raised no err _ :: future =>
      some (no, err, flight no t (i + 1) ((layout (t.take i)).getD []) none false future)
    | _ => none

def landingOf (no : Nat) (t : Trace) : Option Landing :=
  (landings t).findSome? fun (no', _, landing) => if no = no' then some landing else none

end Cringle.Tracked
