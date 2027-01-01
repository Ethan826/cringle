import Program
/-! What a program means, read from its own text. This file does not import the machine, but the
order of the events, their numbers and the places where a cancellation can come follow its steps.

`reads` goes through a program as a person would and takes each event that the design
asks for from the front of a recorded trace. The trace supplies only what the program
cannot decide: when the caller cancels, what the host answers, and whether the runner
fails. So a trace that leaves out a cleanup, or changes a result, does not fit. -/
namespace Cringle.Tracked.Meaning

/-- What surrounds a piece of code, innermost first. -/
inductive Around
  | handler (id : Id) (key : Nat) (clause : Val → Prog)
  | recovery (id : Id) (selects : Stop → Pick)
  | scope (id : Id)
  /-- Cleanup of the library. It may ask for anything, and no cancellation reaches it. -/
  | cleanup
  /-- This exit is closing the code here, so it may ask for nothing (rule 2). -/
  | closing (x : Exit)

/-- What is still unread, and what the reader has to remember. -/
structure Page where
  left : Trace
  fresh : Nat := 0
  canceled : Option Err := none
  errors : List (Nat × Err) := []
  /-- The errors that the library has caught, oldest first. -/
  noticed : List Nat := []
  /-- What each scope has to release, newest first: the scope, the resource, the release. -/
  owed : List (Id × Id × Prog) := []
  /-- JavaScript replaced this exit in the generator that runs now, so its code goes on. -/
  replaced : Option Exit := none

inductive Halt
  /-- The trace is a prefix of the run, and it ends here. -/
  | cut
  /-- The program would do something else here. -/
  | wrong
  | outOfFuel

abbrev Read := StateT Page (Except Halt)

/-- The caller may cancel here. Only the first time counts. The machine hears a cancellation at
the start of each of its steps. The reader listens before the first event of a step, and never
between two events of one step. -/
def hear : Read Unit := modify fun page =>
  match page.left, page.canceled with
  | .cancel reason :: rest, none => { page with left := rest, canceled := some reason }
  | _, _ => page

/-- The next event, which follows at once. -/
def take : Read Event := do
  match (← get).left with
  | [] => throw .cut
  | e :: rest => modify ({ · with left := rest }); return e

def atOnce (e : Event) : Read Unit := do
  unless (← take) = e do throw .wrong

/-- An event that comes first in its step. The others of that step follow `atOnce`. -/
def event (e : Event) : Read Unit := do hear; atOnce e

/-- Every block, step and error gets the next number. -/
def number : Read Nat := modifyGet fun page => (page.fresh, { page with fresh := page.fresh + 1 })

def raised (e : Err) (by_ : By) : Read Nat := do
  let no ← number
  atOnce (.raised no e by_)
  return no

def throws (e : Err) (by_ : By) : Read Out := return .thrown (← raised e by_) e

/-- The library catches an error. Only the first time counts. -/
def notice (no : Nat) : Read Unit := do
  unless (← get).noticed.contains no do
    atOnce (.noticed no)
    modify fun page => { page with noticed := page.noticed ++ [no] }

/-- What a block catches when its body ends, before its cleanup runs. -/
def noticeOut : Out → Read Unit
  | .thrown no _ => notice no
  | _ => return

/-- Adds a cleanup error to the exit (rule 5). -/
def note (no : Nat) (e : Err) : Read Unit := do
  notice no
  modify fun page => { page with errors := page.errors ++ [(no, e)] }

/-- What surrounds the code that runs now. -/
def here (around : List Around) : Read (List Around) := do
  match (← get).replaced with
  | some x => return .closing x :: around
  | none => return around

/-- The exit that forbids requests here, unless cleanup of the library is nearer. -/
def forbids : List Around → Option Exit
  | .closing x :: _ => some x
  | .cleanup :: _ | [] => none
  | _ :: rest => forbids rest

/-- The runner looks for a cancellation only where nothing closes or cleans up (rule 8). -/
def isOpen (around : List Around) : Bool :=
  around.all fun | .cleanup | .closing _ => false | _ => true

/-- Rule 2: the code here does not go on, and an error says why. -/
def refuse (x : Exit) (e : Err) : Read Out := do
  note (← raised e .library) e
  return .leave x

def isAbort (e reason : Err) : Bool := e = reason || e = .abortError reason

/-- A checkpoint (rules 8 and 9). -/
def look (around : List Around) (out : Out) : Read Out := do
  match (← get).canceled, isOpen (← here around), out with
  | some reason, true, .value _ => atOnce .seen; return .leave (.cancelled reason)
  | some reason, true, .thrown no e =>
    atOnce .seen
    return .leave (if isAbort e reason then .cancelled reason else .defect no e)
  | _, _, _ => return out

/-- A block of the library has ended (rules 2 and 8). -/
def endBlock (around : List Around) (out : Out) : Read Out := do
  match forbids (← here around), out with
  | some x, .value _ => refuse x .endedEarly
  | some x, .thrown no e => note no e; refuse x .endedEarly
  | _, _ => look around out

/-- Runs a part that the library closes. If JavaScript replaced an exit in it, the exit
goes on here, and an error that comes out is a cleanup error (rule 1). -/
def part (inside : Read Out) : Read Out := do
  let before ← modifyGet fun page => (page.replaced, { page with replaced := none })
  let out ← inside
  let replaced ← modifyGet fun page => (page.replaced, { page with replaced := before })
  match replaced, out with
  | some x, .thrown no e => hear; note no e; return .leave x
  | some x, _ => return .leave x
  | none, _ => return out

/-- `yield*` of a generator. If JavaScript replaced an exit in it, only an error gets
out, and a `catch` of the caller may take it (rule 1). -/
def callee (inside : Read Out) : Read Out := do
  let before ← modifyGet fun page => (page.replaced, { page with replaced := none })
  let out ← inside
  let replaced := (← get).replaced
  modify ({ · with replaced := before <|> replaced })
  match replaced, out with
  | some x, .value _ => return .leave x
  | _, _ => return out

def enter (kind : Kind) : Read Id := do
  let id ← number
  atOnce (.enter id kind)
  return id

def why : Out → Why
  | .value v => .returned v
  | .thrown no _ => .threw no
  | .leave _ => .closing

/-- One step of the host. `opens` is the scope and the release of what it opens. -/
def host (around : List Around) (opens : Option (Id × (Val → Prog))) : Read Out := do
  let around' ← here around
  if let some x := forbids around' then return ← refuse x .refused
  if (← get).canceled.isSome && isOpen around' then return ← look around (.value 0)
  let step ← number
  match ← take with
  | .raised no e .runner =>
    unless no = step && isOpen around' do throw .wrong
    return .leave (.defect no e)
  | e => unless e = .began step opens.isSome !(isOpen around') do throw .wrong
  hear
  match ← take with
  | .ended step' (.ok v) =>
    unless step' = step do throw .wrong
    if let some (scope, release) := opens then
      atOnce (.owned step scope)
      modify fun page => { page with owed := (scope, step, release v) :: page.owed }
    look around (.value v)
  | .ended step' (.fail e) =>
    unless step' = step do throw .wrong
    match (← get).canceled with
    | some reason =>
      if isOpen around' && isAbort e reason then look around (.value 0)
      else look around (← throws e .host)
    | none => throws e .host
  | _ => throw .wrong

/-- Nobody answers a request, or no scope is around it (rule 10). In the library's cleanup that is
an error like any other. Elsewhere the runner fails there, unless it sees a cancellation first. -/
def unanswered (around : List Around) : Read Out := do
  unless isOpen (← here around) do return ← throws .unhandled .library
  if (← get).canceled.isSome then return ← look around (.value 0)
  return .leave (.defect (← raised .unhandled .unanswered) .unhandled)

/-- Who takes a stop (rules 3 and 6). -/
inductive Taker
  | recovery (id : Id) | wholeRun | nobody
  | forbidden (x : Exit)

/-- Cleanup of the library hides every recovery outside it. -/
def takerOf (s : Stop) : List Around → Taker
  | [] => .wholeRun
  | .closing x :: _ => .forbidden x
  | .cleanup :: _ => .nobody
  | .recovery id selects :: rest => if selects s = .passes then takerOf s rest else .recovery id
  | _ :: rest => takerOf s rest

/-- The answer to a request, if one is found before the exit that forbids it. -/
inductive Found (α : Type)
  | found (a : α) | nobody
  | forbidden (x : Exit)

/-- The nearest handler, and what surrounds its clause: what is around the handler.
`inCleanup` says that cleanup of the library is nearer than any exit. The clause then runs
in that cleanup too. -/
def handlerOf (key : Nat) (inCleanup : Bool) :
    List Around → Found (Id × (Val → Prog) × List Around)
  | [] => .nobody
  | .handler id key' clause :: rest =>
    if key = key' then .found (id, clause, if inCleanup then .cleanup :: rest else rest)
    else handlerOf key inCleanup rest
  | .cleanup :: rest => handlerOf key true rest
  | .closing x :: rest => if inCleanup then handlerOf key inCleanup rest else .forbidden x
  | _ :: rest => handlerOf key inCleanup rest

/-- The nearest scope, which owns what is opened here (rule 7). -/
def scopeOf (inCleanup : Bool) : List Around → Found Id
  | [] => .nobody
  | .scope id :: _ => .found id
  | .cleanup :: rest => scopeOf true rest
  | .closing x :: rest => if inCleanup then scopeOf inCleanup rest else .forbidden x
  | _ :: rest => scopeOf inCleanup rest

end Cringle.Tracked.Meaning
