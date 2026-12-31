import Program
/-! The small programs of the search. -/
namespace Cringle.Tracked

/-- The programs of sketch/tracked/search, and a plain `finally` with any code. -/
inductive Small
  | ret | io
  /-- A step and then a line, in one generator. -/
  | works
  | fails | raise | halt | stop | ask
  /-- Asks for another operation. compare.mjs gives its key the same text (rule 10). -/
  | askOther
  /-- Throws the reason of the abort. -/
  | throwsReason
  /-- Throws a value that looks like the library's own report. -/
  | forges
  /-- Throws the error that reading a tag throws in `unread`. -/
  | raisesTag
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
  /-- Handles the other operation. -/
  | handleOther (clause a : Small)
deriving Inhabited

def Small.size : Small → Nat
  | .unread a b | .goesOn _ a b | .seq a b | .recover a b | .tryCatch a b | .tryFinally _ a b
  | .ensuring a b => a.size + b.size + 1
  | .scoped a | .handle _ a | .handleOther _ a | .finalizer a | .loop a | .early a => a.size + 1
  | _ => 1

/-- Labels say what the line is, and which node it belongs to. -/
def stepLabel := 1000
def failLabel := 2000
def haltLabel := 3000

def reason : Err := .user 7777

def lineThen (label : Nat) (p : Prog) : Prog := .bind (.code label) fun _ => p

/-- The line of node `n` that says which value it got. It is above every other label. -/
def receivedLabel := 4000
def got (value n : Nat) : Nat := receivedLabel * (value + 1) + n

/-- A number for each error, so that a line can say which one a `catch` got. -/
def errorNo : Err → Nat
  | .user n => if n = 7777 then 901 else n
  | .abortError _ => 902 | .unreadable _ => 903 | .stopInCleanup => 904 | .refused => 905
  | .endedEarly => 906 | .unhandled => 907
  | .cleanup v parts => 1000 + 10 * v + parts.length

def stopNo : Stop → Nat
  | .none => 900
  | .failure e => errorNo e

/-- Gives each node its own number, in the order in which JavaScript reads them.
Each node is a generator, so each use of one in another is a call. Code that gets a value,
an error or a stop has a line that says which. -/
def Small.prog (n : Nat) : Small → Prog
  | .ret => .ret n
  | .io => lineThen (stepLabel + n) .host
  | .works => lineThen (stepLabel + n) (.bind .host fun _ => .code n)
  | .fails => lineThen (failLabel + n) .host
  | .raise => .raise (.user n)
  | .throwsReason => .raise reason
  | .forges => .raise .refused
  | .raisesTag => .raise (.user 9)
  | .halt => .code (haltLabel + n)
  | .stop => .stop (.failure (.user n))
  | .ask => .ask 0 n
  | .askOther => .ask 1 n
  | .acquire isBroken =>
    let label := if isBroken then failLabel else stepLabel
    lineThen (stepLabel + n) 
      (.acquire fun v => lineThen (got v n) (lineThen (label + n) .host))
  | .finalizer a => .finalizer (a.prog (n + 1))
  | .loop a => .forever (a.prog (n + 1))
  | .unread a b => .recover (fun _ => .throws (.user 9)) (a.prog (n + 1)) fun _ => second a b
  | .goesOn waits a b =>
    let closes := if waits then lineThen (stepLabel + n) .host else .stop (.failure (.user n))
    .bind (.tryFinally closes (.code n) .jumps) fun _ =>
      .bind (.call (a.prog (n + 1))) fun v => lineThen (got v n) (second a b)
  | .early a =>
    let stops := .tryFinally (.stop (.failure (.user n))) (.call (a.prog (n + 1))) .jumps
    .tryFinally (.raise (.user n)) stops .falls
  | .seq a b => .bind (.call (a.prog (n + 1))) fun v => lineThen (got v n) (second a b)
  | .recover a b => .recover (fun _ => .takes) (a.prog (n + 1)) fun s =>
      lineThen (got (stopNo s) n) (second a b)
  | .tryCatch a b => .tryCatch (.call (a.prog (n + 1))) fun e =>
      lineThen (got (errorNo e) n) (second a b)
  | .tryFinally tail a b => .tryFinally (.call (a.prog (n + 1))) (lineThen n (second a b)) tail
  | .ensuring a b => .ensuring (a.prog (n + 1)) (second a b)
  | .scoped a => .scoped (a.prog (n + 1))
  | .handle clause a =>
    .handle 0 (fun v => lineThen (got v n) (clause.prog (n + 500))) (a.prog (n + 1))
  | .handleOther clause a =>
    .handle 1 (fun v => lineThen (got v n) (clause.prog (n + 500))) (a.prog (n + 1))
where second (a b : Small) := .call (b.prog (n + 1 + a.size))

/-- A handler and a scope around the program, as in the search. The handler takes no step. -/
def Small.closed (p : Small) : Prog :=
  .scoped (.handle 0 (fun v => lineThen (got v 999) (.ret (v + 1))) (p.prog 1))

structure Grammar where
  leaves : List Small
  unary : List (Small → Small)
  binary : List (Small → Small → Small)
  /-- Whether the programs run without the handler and the scope of `closed`. -/
  isBare : Bool := false

/-- The whole program that runs for one of these. -/
def Grammar.whole (g : Grammar) (p : Small) : Prog := if g.isBare then p.prog 1 else p.closed

/-- Every kind of node. -/
def wide : Grammar where
  leaves := [.ret, .io, .fails, .raise, .throwsReason, .halt, .stop, .ask, .acquire false,
      .acquire true]
  unary := [.scoped, .handle .ret, .handle .fails, .handle .stop, .handle (.acquire false)]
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
  unary := [.tryFinally .jumps .io .ret, .tryFinally .falls .io .raise, .tryFinally .falls .stop
      .raise,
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

/-- Its cleanup fails twice. The second error has the value that `unread` throws (F51). -/
def badTwice : Small := .ensuring .stop (.ensuring .raise .raisesTag)

/-- Errors that look like the library's (A4), tags that throw, and `addFinalizer`. -/
def errors : Grammar where
  leaves := [.ret, .forges, .stop, .works, badCleanup, badTwice]
  unary := [.finalizer, .scoped]
  binary := [.unread, .tryCatch, .tryFinally .falls, .ensuring]

/-- Loops that a cancellation can end. Each round has a step of the host, a block, or a
request to a handler. A plain `finally` may be in the loop or around it. -/
def loops : Grammar where
  leaves := [.ret, .io, .stop, .ask, .acquire false]
  unary := [fun a => .loop (.seq a .io), fun a => .loop (.ensuring a .ret),
    fun a => .loop (.seq a .ask), fun a => .loop (.tryFinally .falls .io a), .scoped]
  binary := [.seq, .recover, .tryCatch, .tryFinally .falls, .tryFinally .jumps, .ensuring]

/-- A handler that only answers, also in cleanup and in a `finally` of a closing program.
The code after the request says whether it went on. -/
def answers : Grammar where
  leaves := [.stop, .ask, .io]
  unary := [.handle .ret]
  binary := [.seq, .tryFinally .falls, .ensuring]

/-- A clause that throws before it takes a step, with a cancellation just before or not (F50).
The program may catch the error, also in cleanup and in a `finally` of a closing program. -/
def refusals : Grammar where
  leaves := [.stop, .ask, .io]
  unary := [.handle .raise, .handle (.seq .halt .raise)]
  binary := [.seq, .tryCatch, .tryFinally .falls, .ensuring]

/-- Nothing answers a request but what the program has itself, and no scope is around it
(rule 10). A clause may ask too, a `catch` may be in cleanup, and an exception may enter a `finally`
that asks. `halt` cancels just before a request. -/
def unanswered : Grammar where
  leaves := [.ask, .askOther, .io, .raise, .halt, .stop, .acquire false]
  unary := [.scoped, .handle .ret, .handle .askOther, .handleOther .ret, .finalizer,
    (.tryCatch · .ret)]
  binary := [.seq, .recover, .tryCatch, .tryFinally .falls, .ensuring]
  isBare := true

def Small.hasLoop : Small → Bool
  | .loop _ => true
  | .unread a b | .goesOn _ a b | .seq a b | .recover a b | .tryCatch a b | .tryFinally _ a b
  | .ensuring a b
  | .handle a b | .handleOther a b => a.hasLoop || b.hasLoop
  | .scoped a | .finalizer a | .early a => a.hasLoop
  | _ => false

/-- The code of a `finally` that lets no closing program go on, as far as the search knows: it
neither jumps nor throws, or a `catch` in it takes the error. `mayThrow` says that one does. The
third attack found a larger program for which this is false (F48). -/
def Small.isCalm (mayThrow : Bool) : Small → Bool
  | .raise | .throwsReason | .forges | .raisesTag => mayThrow
  | .loop _ | .early _ | .goesOn .. | .tryFinally .jumps .. => false
  | .finalizer a => !a.hasLoop
  | .tryCatch a b => a.isCalm true && b.isCalm mayThrow
  | .ensuring a b => a.isCalm mayThrow && !b.hasLoop
  | .unread a b | .seq a b | .recover a b | .handle a b | .handleOther a b
  | .tryFinally .falls a b =>
    a.isCalm mayThrow && b.isCalm mayThrow
  | .scoped a => a.isCalm mayThrow
  | _ => true

/-- `Looks`, for the programs of this file. `asks` counts an answer as a look. -/
def Small.looks (asks : Bool) : Small → Bool
  | .ask | .askOther => asks
  | .seq a b => a.looks asks || b.looks asks
  | .tryCatch a b => a.looks asks && b.looks asks
  | .recover a _ | .unread a _ | .handle _ a | .handleOther _ a | .tryFinally .falls a _ =>
    a.looks asks
  | .ret | .halt | .finalizer _ | .goesOn .. | .early _ | .tryFinally .jumps .. => false
  | _ => true

/-- The programs that the search tries. They end after a cancellation in every run so far. They
are more than `Stoppable`, which has no plain `finally`. -/
def Small.isStoppable (asks inLoop : Bool) : Small → Bool
  | .loop a => a.isStoppable asks true && a.looks asks
  | .early a => !asks && !inLoop && !a.hasLoop
  | .goesOn _ a b =>
    !asks && !inLoop && a.isStoppable asks inLoop && b.isStoppable asks inLoop
  | .tryFinally tail a b => a.isStoppable asks inLoop &&
    ((!asks && !inLoop && !b.hasLoop) || (tail = .falls && b.isCalm false))
  | .ensuring a b => a.isStoppable asks inLoop && !b.hasLoop
  | .handle c a | .handleOther c a => !c.hasLoop && a.isStoppable asks inLoop
  | .finalizer a => !a.hasLoop
  | .scoped a => a.isStoppable asks inLoop
  | .unread a b | .seq a b | .recover a b | .tryCatch a b =>
    a.isStoppable asks inLoop && b.isStoppable asks inLoop
  | _ => true

/-- Every program of each size up to the limit. -/
def smallUpTo (g : Grammar) (limit : Nat) : List Small := Id.run do
  let mut bySize : Array (List Small) := #[[], g.leaves]
  for size in [2:limit + 1] do
    let one := bySize[size - 1]!.flatMap fun a => g.unary.map (· a)
    let two := (List.range (size - 2)).flatMap fun i =>
      bySize[i + 1]!.flatMap fun a => bySize[size - 2 - i]!.flatMap fun b => g.binary.map (· a b)
    bySize := bySize.push (one ++ two)
  return bySize.toList.flatten.filter fun p => p.isStoppable true false || p.isStoppable false false

def grammarNamed : Option String → Grammar
  | some "closing" => closing
  | some "clauses" => clauses
  | some "blocks" => blocks
  | some "restarts" => restarts
  | some "errors" => errors
  | some "loops" => loops
  | some "answers" => answers
  | some "refusals" => refusals
  | some "unanswered" => unanswered
  | _ => wide

end Cringle.Tracked
