import Search
/-! Random programs, larger than the search can enumerate. They lean toward generators
that go on after JavaScript replaced a close, since the attack found its cases there.
The same seed gives the same programs. -/
namespace Cringle.Tracked.Random

abbrev Gen := StateM Nat
instance : Inhabited (Gen Prog) := ⟨pure (.ret 0)⟩

/-- A number below `n`, from the linear congruential generator of Knuth's MMIX. -/
def below (n : Nat) : Gen Nat :=
  modifyGet fun s =>
    let next := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    (next / 2 ^ 33 % n, next)

def leaf : Gen Prog := do
  match ← below 15 with
  | 0 => return .ret (← below 5)
  | 1 | 2 => return .code (← below 900)
  | 3 => return .raise (.user (← below 9))
  | 4 => return .raise reason
  | 5 => return .raise (.abortError reason)
  | 6 => return .raise (.cleanup 0 [← below 9])
  | 7 => return .raise (if (← below 2) = 0 then .refused else .endedEarly)
  | 8 => return .stop (.failure (.user (← below 2)))
  | 9 => return .stop .none
  | 10 | 11 => return .host
  | 12 | 13 => return .ask (← below 2) 0
  | _ => return .code haltLabel

/-- What starts to close a program: a stop, or a step in which the caller may cancel. -/
def closes : Gen Prog := return if (← below 2) = 0 then .stop (.failure (.user 0)) else .host

def tail : Gen Tail := return if (← below 2) = 0 then .falls else .jumps

/-- A line that says which value the code got. -/
def saw (value : Nat) (p : Prog) : Prog := lineThen (got value 0) p

/-- One kind of node, with smaller programs from `sub`. -/
def node (sub : Gen Prog) : Gen Prog := do
  let a ← sub
  let b ← sub
  let c ← sub
  match ← below 25 with
  | 0 | 1 | 2 | 3 => return .bind a fun v => saw v b
  | 4 | 5 => return .call a
  | 6 | 7 => return .handle (← below 2) (fun v => saw v a) b
  | 8 | 9 =>
    let kind ← below 4
    return .recover (fun
      | .none => if kind = 0 then .passes else .takes
      | .failure e =>
        if kind = 1 then .throws (.user 9) else if kind = 2 || e = .user 0 then .takes else .passes)
      a fun s => saw (stopNo s) b
  | 10 | 11 => return .tryCatch a fun e => saw (errorNo e) b
  | 12 | 13 | 14 => return .tryFinally a b (← tail)
  | 15 => return .ensuring a b
  | 16 => return .scoped a
  | 17 => return .acquire fun v => saw v a
  | 18 => return .finalizer a
  -- A jump, or a throw that is caught, replaces a close.
  | 19 | 20 => return .bind (.tryFinally (← closes) a .jumps) fun _ => .bind b fun _ => c
  | 21 | 22 =>
    return .bind (.tryCatch (.tryFinally (← closes) (.raise (.user 8)) .falls) fun _ => a)
      fun _ => b
  -- An error is on its way when the program stops (F41).
  | 23 =>
    return .tryCatch
      (.call (.tryFinally (.raise (.user 7)) (.tryFinally (← closes) a .jumps) .falls)) fun _ => b
  | _ => return .handle 0 (fun _ => a) (.bind (.tryCatch (.ask 0 0) fun _ => b) fun _ => c)

def program : Nat → Gen Prog
  | 0 => leaf
  | depth + 1 => do
    if (← below 6) = 0 then leaf else node (program (depth - (← below 2)))
termination_by depth => depth
decreasing_by all_goals omega

/-- What the world does: at most one cancellation or failure of the runner, and any
answer of the host. -/
def world (length : Nat) : Gen (Array Input) := do
  let cancelAt ← below (length + length / 2)
  let breaksAt ← below (length * 6)
  let mut inputs := #[]
  for n in [0:length] do
    let reply : Reply := match ← below 10 with
      | 0 => .fail (.user 50) | 1 => .fail reason | 2 => .fail (.abortError reason)
      | 3 => .fail (.unreadable 1) | value => .ok value
    inputs := inputs.push {
      cancel := if n = cancelAt then some reason else none
      breaks := if n ≥ breaksAt then some (.unreadable 0) else none, reply }
  return inputs

def play (p : Prog) (inputs : Array Input) : State := Id.run do
  let mut s := start p
  for n in [0:900] do
    if s.mode matches .settled then return s
    s := step (inputs[n]?.getD {}) s
  return s

/-- Runs `count` random programs, and prints the shortest bad trace of each claim. -/
def search (count depth seed : Nat) : IO Unit := do
  let mut seed := seed
  let mut long := 0
  let mut bad := 0
  let mut worst : List (String × Nat × String) := []
  for _ in [0:count] do
    let ((p, inputs), next) := (do
      let p := Prog.scoped (.handle 0 (fun _ => .code 999) (← program depth))
      return (p, ← world (10 + (← below 90))) : Gen _).run seed
    seed := next
    let s := play p inputs
    let size := s.trace.length
    if size > 30 then long := long + 1
    let faults := faultsIn p s ++ worldFaults p inputs 900
    if !faults.isEmpty then bad := bad + 1
    for claim in faults do
      if (worst.find? (·.1 = claim)).all (size < ·.2.1) then
        worst := (claim, size, s!"{repr s.trace}") :: worst.filter (·.1 ≠ claim)
  for (claim, size, trace) in worst do IO.println s!"{claim}, {size} events\n{trace}"
  IO.println s!"{count} programs, {long} traces over 30 events, {bad} faults {worst.map (·.1)}"
  if bad > 0 || long = 0 then throw (IO.userError "the search failed")

end Cringle.Tracked.Random
