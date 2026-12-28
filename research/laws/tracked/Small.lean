import Program
/-! The small programs of the search. -/
namespace Cringle.Tracked

/-- The programs of sketch/tracked/search, and a plain `finally` with any code. -/
inductive Small
  | ret | io
  /-- A step and then a line, in one generator. -/
  | works
  | fails | raise | halt | stop | ask
  /-- Throws the reason of the abort. -/
  | throwsReason
  /-- Throws a value that looks like the library's own report. -/
  | forges
  | acquire (isBroken : Bool)
  | finalizer (a : Small)
  | loop (a : Small)
  /-- `catchTag` where reading the tag of the error throws. -/
  | unread (a b : Small)
  /-- One generator that goes on, since a jump replaced its close. It calls `a`, runs a
  line of its own and calls `b`. A step or a stop closes it. -/
  | goesOn (waits : Bool) (a b : Small)
  /-- An error is on its way through a `finally`, whose code stops and jumps (F41). -/
  | early (a : Small)
  | seq (a b : Small) | recover (a b : Small) | tryCatch (a b : Small)
  | tryFinally (tail : Tail) (a b : Small) | ensuring (a b : Small)
  | scoped (a : Small) | handle (clause a : Small)
deriving Inhabited

def Small.size : Small → Nat
  | .unread a b | .goesOn _ a b | .seq a b | .recover a b | .tryCatch a b | .tryFinally _ a b
  | .ensuring a b => a.size + b.size + 1
  | .scoped a | .handle _ a | .finalizer a | .loop a | .early a => a.size + 1
  | _ => 1

/-- Labels say what the line is, and which node it belongs to. -/
def stepLabel := 1000
def failLabel := 2000
def haltLabel := 3000

def reason : Err := .user 7777

def lineThen (label : Nat) (p : Prog) : Prog := .bind (.code label) fun _ => p

/-- Gives each node its own number, in the order in which JavaScript reads them.
Each node is a generator, so each use of one in another is a call. -/
def Small.prog (n : Nat) : Small → Prog
  | .ret => .ret 0
  | .io => lineThen (stepLabel + n) .host
  | .works => lineThen (stepLabel + n) (.bind .host fun _ => .code n)
  | .fails => lineThen (failLabel + n) .host
  | .raise => .raise (.user n)
  | .throwsReason => .raise reason
  | .forges => .raise .refused
  | .halt => .code (haltLabel + n)
  | .stop => .stop (.failure (.user 0))
  | .ask => .ask 0 0
  | .acquire isBroken =>
    let label := if isBroken then failLabel else stepLabel
    lineThen (stepLabel + n) (.acquire fun _ => lineThen (label + n) .host)
  | .finalizer a => .finalizer (a.prog (n + 1))
  | .loop a => .forever (a.prog (n + 1))
  | .unread a b => .recover (fun _ => .throws (.user 9)) (a.prog (n + 1)) fun _ => second a b
  | .goesOn waits a b =>
    let closes := if waits then lineThen (stepLabel + n) .host else .stop (.failure (.user 0))
    .bind (.tryFinally closes (.code n) .jumps) fun _ =>
      .bind (.call (a.prog (n + 1))) fun _ => lineThen n (second a b)
  | .early a =>
    let stops := .tryFinally (.stop (.failure (.user 0))) (.call (a.prog (n + 1))) .jumps
    .tryFinally (.raise (.user n)) stops .falls
  | .seq a b => .bind (.call (a.prog (n + 1))) fun _ => lineThen n (second a b)
  | .recover a b => .recover (fun _ => .takes) (a.prog (n + 1)) fun _ => lineThen n (second a b)
  | .tryCatch a b => .tryCatch (.call (a.prog (n + 1))) fun _ => lineThen n (second a b)
  | .tryFinally tail a b => .tryFinally (.call (a.prog (n + 1))) (lineThen n (second a b)) tail
  | .ensuring a b => .ensuring (a.prog (n + 1)) (second a b)
  | .scoped a => .scoped (a.prog (n + 1))
  | .handle clause a => .handle 0 (fun _ => clause.prog (n + 500)) (a.prog (n + 1))
where second (a b : Small) := .call (b.prog (n + 1 + a.size))

/-- A handler and a scope around the program, as in the search. -/
def Small.closed (p : Small) : Prog := .scoped (.handle 0 (fun _ => .code 999) (p.prog 1))

structure Grammar where
  leaves : List Small
  unary : List (Small → Small)
  binary : List (Small → Small → Small)

/-- Every kind of node. -/
def wide : Grammar where
  leaves := [.ret, .io, .fails, .raise, .throwsReason, .halt, .stop, .ask, .acquire false, .acquire true]
  unary := [.scoped, .handle .fails, .handle .stop, .handle (.acquire false)]
  binary := [.seq, .recover, .tryCatch, .tryFinally .falls, .tryFinally .jumps, .ensuring]

/-- Few kinds, for larger programs in which JavaScript replaces a close. -/
def closing : Grammar where
  leaves := [.stop, .io, .raise]
  unary := []
  binary := [.seq, .tryCatch, .tryFinally .falls, .tryFinally .jumps, .ensuring]

/-- Blocks of the library in a plain `finally`, recoveries, and jumps that complete. -/
def blocks : Grammar where
  leaves := [.ret, .io, .stop, .raise]
  unary := [.scoped]
  binary := [.seq, .recover, .tryCatch, .tryFinally .falls, .tryFinally .jumps, .ensuring]

/-- Handlers whose clause replaces a close, and recoveries whose replacement does. -/
def clauses : Grammar where
  leaves := [.ask, .ret, .io, .tryFinally .falls .io .raise]
  unary := [.tryFinally .jumps .io .ret, .tryFinally .falls .io .raise, .tryFinally .falls .stop .raise,
    .tryFinally .falls .stop .ret].map .handle ++ [.recover .stop]
  binary := [.seq, .tryCatch, .tryFinally .falls]

/-- What a generator does after JavaScript replaced its close. The attack on the first
statements found its cases A1 to A3 here. -/
def restarts : Grammar where
  leaves := [.ret, .raise, .ask]
  unary := [(.goesOn false · .ret), (.goesOn true · .ret), .early, (.recover · .ret)]
  binary := [.tryCatch, .tryFinally .falls, .tryFinally .jumps]

/-- A recovery whose program had a cleanup that failed. The exit lists that error. -/
def badCleanup : Small := .recover (.ensuring .stop .raise) .ret

/-- Errors that look like the library's (A4), tags that throw, and `addFinalizer`. -/
def errors : Grammar where
  leaves := [.ret, .forges, .stop, .works, badCleanup]
  unary := [.finalizer, .scoped]
  binary := [.unread, .tryCatch, .tryFinally .falls, .ensuring]

/-- Loops that a cancellation can end. Each round has a step of the host. -/
def loops : Grammar where
  leaves := [.ret, .io, .stop, .acquire false]
  unary := [fun a => .loop (.seq a .io), fun a => .loop (.ensuring a .ret), .scoped]
  binary := [.seq, .recover, .tryCatch, .tryFinally .jumps, .ensuring]

def Small.hasLoop : Small → Bool
  | .loop _ => true
  | .unread a b | .goesOn _ a b | .seq a b | .recover a b | .tryCatch a b | .tryFinally _ a b
  | .ensuring a b
  | .handle a b => a.hasLoop || b.hasLoop
  | .scoped a | .finalizer a | .early a => a.hasLoop
  | _ => false

/-- `Stoppable`, for the programs of this file. -/
def Small.isStoppable (inLoop : Bool) : Small → Bool
  | .loop a => a.isStoppable true
  | .early a => !inLoop && !a.hasLoop
  | .goesOn _ a b => !inLoop && a.isStoppable inLoop && b.isStoppable inLoop
  | .tryFinally _ a b => !inLoop && a.isStoppable inLoop && !b.hasLoop
  | .ensuring a b => a.isStoppable inLoop && !b.hasLoop
  | .handle c a => !c.hasLoop && a.isStoppable inLoop
  | .finalizer a => !a.hasLoop
  | .scoped a => a.isStoppable inLoop
  | .unread a b | .seq a b | .recover a b | .tryCatch a b => a.isStoppable inLoop && b.isStoppable inLoop
  | _ => true

/-- Every program of each size up to the limit. -/
def smallUpTo (g : Grammar) (limit : Nat) : List Small := Id.run do
  let mut bySize : Array (List Small) := #[[], g.leaves]
  for size in [2:limit + 1] do
    let one := bySize[size - 1]!.flatMap fun a => g.unary.map (· a)
    let two := (List.range (size - 2)).flatMap fun i =>
      bySize[i + 1]!.flatMap fun a => bySize[size - 2 - i]!.flatMap fun b => g.binary.map (· a b)
    bySize := bySize.push (one ++ two)
  return bySize.toList.flatten.filter (·.isStoppable false)

def grammarNamed : Option String → Grammar
  | some "closing" => closing
  | some "clauses" => clauses
  | some "blocks" => blocks
  | some "restarts" => restarts
  | some "errors" => errors
  | some "loops" => loops
  | _ => wide

end Cringle.Tracked
