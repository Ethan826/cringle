import Random
/-! Random programs whose code depends on the values, errors and stops that it gets: they say
which one they got, choose a branch by it, or pass it on. Some of them loop. Each one also
runs once with the lines of `announce`. The same seed gives the same programs. -/
namespace Cringle.Tracked.Values
open Random (below tail)

abbrev Gen := StateM Nat
instance : Inhabited (Gen Prog) := ⟨pure (.ret 0)⟩

/-- Which loops a program may have. In `asking`, a round may meet only the answer of a handler.
In `stepping`, it meets another checkpoint. -/
inductive Loops
  | none | asking | stepping
deriving DecidableEq

/-- What the place of a piece of code allows in it. -/
structure Place where
  loops : Loops
  /-- Each plain `finally` neither jumps nor throws (`Small.isCalm`). -/
  isStrict : Bool
  /-- This is the code of such a `finally`, and may or may not throw. -/
  calm : Option Bool := none

/-- Cleanup of the library, and the clauses of handlers: anything that is finite. -/
def Place.free : Place := { loops := .none, isStrict := false }

def saw (value : Nat) (p : Prog) : Prog := lineThen (value % 1000) p

def leaf (place : Place) (v : Nat) : Gen Prog := do
  let throws (e : Err) : Prog := if place.calm = some false then .ret v else .raise e
  match ← below 15 with
  | 0 | 1 => return .ret (v + (← below 3))
  | 2 | 3 => return .code (v * 10 + (← below 5))
  | 4 => return throws (.user (v + (← below 3)))
  | 5 => return throws reason
  | 6 => return throws (.cleanup v [← below 9])
  | 7 => return .stop (.failure (.user (v % 3)))
  | 8 => return .stop .none
  | 9 | 10 => return .host
  | 11 | 12 | 13 => return .ask (← below 2) (v + 1)
  | _ => return .code (v + 1)

/-- One round has the body and something that makes the runner look. -/
def loop (place : Place) (body calm : Prog) : Gen Prog := do
  let looks : Prog := match ← below 5 with
    | 0 => .host
    | 1 => .ensuring (.ret 0) (.code 1)
    | 2 => .acquire fun v => .code v
    | 3 => .tryFinally .host calm .falls
    | _ => if place.loops = .asking then .ask 0 0 else .scoped (.ret 1)
  return .forever (if (← below 2) = 0 then .bind body fun _ => looks else .bind looks fun _ => body)

def recovery (kind : Nat) (s : Stop) : Pick :=
  match s with
  | .none => if kind = 0 then .passes else .takes
  | .failure e =>
    if kind = 1 then .throws (.user 9) else if kind = 2 || e = .user 0 then .takes else .passes

/-- One kind of node. `sub` makes a smaller program for a place. -/
def node (place : Place) (sub : Place → Gen Prog) : Gen Prog := do
  let calmly (throws : Bool) := sub { Place.free with calm := some throws }
  let a ← sub place
  match ← below 28 with
  | 0 | 1 | 2 | 3 =>
    let b ← sub place
    let c ← sub place
    return .bind a fun v => if v % 2 = 0 then saw v b else c
  | 4 | 5 => return .call a
  | 6 | 7 | 8 | 9 =>
    let clause ← sub { Place.free with calm := place.calm }
    let answers (v : Val) : Prog :=
      if v % 3 = 0 then clause else saw v (.bind clause fun w => .ret (v + w))
    return .handle (← below 2) answers a
  | 10 | 11 | 12 =>
    let kind ← below 4
    let b ← sub place
    let c ← sub place
    return .recover (recovery kind) a fun
      | .none => b
      | .failure e => saw (errorNo e) c
  | 13 | 14 | 15 =>
    let tried ← if place.calm.isSome then sub { place with calm := some true } else pure a
    let b ← sub place
    return .tryCatch tried fun e => saw (errorNo e) b
  | 16 | 17 | 18 | 19 =>
    if place.isStrict || place.calm.isSome then
      return .tryFinally a (← calmly (place.calm.getD false)) .falls
    else return .tryFinally a (← sub .free) (← tail)
  | 20 | 21 => return .ensuring a (← sub .free)
  | 22 => return .scoped a
  | 23 =>
    let release ← sub .free
    return .acquire fun v => saw v release
  | 24 => return .finalizer (← sub .free)
  | _ =>
    if place.loops = .none then
      let b ← sub place
      return .bind a fun v => saw v b
    loop place (← sub { place with isStrict := true }) (← calmly false)

def program : Nat → Place → Gen Prog
  | 0, place => do leaf place (← below 4)
  | depth + 1, place => do
    if (← below 7) = 0 then leaf place (← below 4) else node place (program depth)

/-- One cancellation, at most one failure of the runner, and steps that answer with
different values. -/
def world (length : Nat) : Gen (Array Input) := do
  let cancelAt ← below length
  let breaksAt ← below (length * 8)
  let mut inputs := #[]
  for n in [0:length] do
    let reply : Reply := match ← below 12 with
      | 0 => .fail (.user 50) | 1 => .fail reason | 2 => .fail (.abortError reason)
      | value => .ok (value % 5)
    inputs := inputs.push {
      cancel := if n = cancelAt then some reason else none
      breaks := if n = breaksAt then some (.unreadable 0) else none, reply }
  return inputs

/-- A program with a scope and a handler around it, and its world. -/
def case (depth : Nat) (loops : Loops) : Gen (Prog × Array Input) := do
  let p ← program depth { loops, isStrict := loops = .asking }
  let answers (v : Val) : Prog :=
    if v % 2 = 0 then .ret (v + 1) else .bind .host fun w => .ret (v + w)
  return (.scoped (.handle 0 answers p), ← world (10 + (← below 60)))

/-- Runs `count` random programs, and prints the shortest bad trace of each claim. -/
def search (count depth seed loops : Nat) : IO Unit := do
  let loops : Loops := if loops = 0 then .none else if loops = 1 then .asking else .stepping
  let mut seed := seed
  let mut long := 0
  let mut bad := 0
  let mut worst : List (String × Nat × String) := []
  for _ in [0:count] do
    let ((p, inputs), next) := (case depth loops).run seed
    seed := next
    let s := Random.play p inputs
    let told := Random.play (announced p) inputs
    if s.trace.length > 30 then long := long + 1
    let own := (faultsIn p s ++ worldFaults p inputs 900).map (·, s.trace)
    let faults := own ++ (announcedFaultsIn told.trace).filterMap fun claim =>
      if own.any (·.1 = claim) then none else some (claim, told.trace)
    if !faults.isEmpty then bad := bad + 1
    for (claim, trace) in faults do
      if (worst.find? (·.1 = claim)).all (trace.length < ·.2.1) then
        worst := (claim, trace.length, s!"{repr trace}") :: worst.filter (·.1 ≠ claim)
  for (claim, size, trace) in worst do IO.println s!"{claim}, {size} events\n{trace}"
  IO.println s!"{count} programs, {long} traces over 30 events, {bad} faults {worst.map (·.1)}"
  if bad > 0 || long = 0 then throw (IO.userError "the search failed")

end Cringle.Tracked.Values
