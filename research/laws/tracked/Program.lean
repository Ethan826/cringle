/-! Programs of the model, and what a run records about them.

A program is plain data. The model has no `next`, `throw` or `return`, so it says
what the design asks for and not how the closing protocol does it. Rules are those
of docs/design.md. -/
namespace Cringle.Tracked

abbrev Id := Nat
abbrev Val := Nat

/-- A thrown value. Equal errors are one JavaScript object, as `Object.is` sees it. -/
inductive Err
  | user (n : Nat)
  /-- An `AbortError` whose `cause` is this value (rule 9, premise P6). -/
  | abortError (cause : Err)
  /-- An error that throws when it is read (premise P8). -/
  | unreadable (n : Nat)
  /-- Cleanup stopped (rule 3). -/
  | stopInCleanup
  /-- A plain `finally` asked for something while the program closed (rule 2). -/
  | refused
  /-- A block of the library ended in the `finally` of a closing program, and the
  rest of that `finally` does not run (rule 2, F36). -/
  | endedEarly
  /-- No handler or no scope. The compiler prevents it, unless two operations have the same key and
  the same types (rule 10). -/
  | unhandled
  /-- `CleanupError` (rule 5): the value of the block and the numbers of its errors. -/
  | cleanup (value : Val) (parts : List Nat)
deriving DecidableEq, Repr

/-- Who threw an error. A program may throw any `Err`: it can rethrow one that it caught
from the library, or build one that looks like it. So the claims never tell the library's
errors by their value, only by this. -/
inductive By
  | code | host | library
  /-- The runner itself failed, and that ends the run (rule 9, F21). -/
  | runner
  /-- Outside the library's cleanup, nobody answers a request or no scope is around it. That ends
  the run (rule 10). In that cleanup, such an error comes from `library`. -/
  | unanswered
deriving DecidableEq, Repr

/-- The two typed stops. -/
inductive Stop
  | none
  | failure (e : Err)
deriving DecidableEq, Repr

/-- What a recovery does with a stop. Reading the tag of an error can throw (rule 9, F26). -/
inductive Pick
  | takes | passes
  | throws (e : Err)
deriving DecidableEq, Repr

/-- How the code of a plain `finally` ends if nothing interrupts it. -/
inductive Tail
  /-- It falls off its end, and the exit goes on. -/
  | falls
  /-- It leaves by `break` or `continue`, and JavaScript drops the exit. A `return`
  is the same with nothing after it. -/
  | jumps
deriving DecidableEq, Repr

inductive Prog
  | ret (v : Val)
  /-- One line of the program's own plain code. The run records the label. -/
  | code (label : Nat)
  /-- Throws any value, also one of the library's (see `By`). -/
  | raise (e : Err)
  | stop (s : Stop)
  /-- One step of the host: `sync` or `promise`. The input decides how it ends. -/
  | host
  /-- A request to the nearest handler with this key. -/
  | ask (key : Nat) (v : Val)
  /-- `acquireRelease`. The open is one step, so it is not a program (rule 7). -/
  | acquire (release : Val → Prog)
  /-- `addFinalizer`: the nearest scope runs this, and nothing is opened. -/
  | finalizer (cleanup : Prog)
  | bind (first : Prog) (next : Val → Prog)
  /-- `yield*` of another generator. It matters when JavaScript replaces a close:
  only the generator with the `catch` or the jump goes on. -/
  | call (p : Prog)
  | handle (key : Nat) (clause : Val → Prog) (body : Prog)
  /-- `catchTag`, `catch` or `catchNone`. `selects` reads the stop. -/
  | recover (selects : Stop → Pick) (body : Prog) (next : Stop → Prog)
  /-- JavaScript's `try` and `catch`. -/
  | tryCatch (body : Prog) (next : Err → Prog)
  /-- JavaScript's `try` and `finally`. -/
  | tryFinally (body cleanup : Prog) (tail : Tail)
  | ensuring (body cleanup : Prog)
  | scoped (body : Prog)
  | forever (body : Prog)

/-- How the run ends, apart from cleanup errors. A defect keeps its error's number. -/
inductive Primary
  | done (v : Val)
  | stopped (s : Stop)
  | cancelled (reason : Err)
  | defect (no : Nat) (e : Err)
deriving DecidableEq, Repr

/-- An exit that closes the program, up to a recovery or the whole run. -/
inductive Exit
  | stop (s : Stop) (to : Option Id)
  | cancelled (reason : Err)
  | defect (no : Nat) (e : Err)

/-- What is on its way out of a block. -/
inductive Out
  | value (v : Val)
  | thrown (no : Nat) (e : Err)
  | leave (x : Exit)

/-- Two kinds of cleanup are the library's. The third is a plain `finally`. -/
inductive Kind
  | scope | ensuring | plain
  /-- These have no cleanup. A handler decides who owns what, a stop ends at a
  recovery, and a generator is what goes on if JavaScript replaces a close. -/
  | handler | recovery | generator
  /-- What a recovery runs after it closed its program. The library closes it too (F42). -/
  | replacement
deriving DecidableEq, Repr

def Kind.cleans : Kind → Bool
  | .scope | .ensuring | .plain => true
  | _ => false

/-- What was on its way out when a cleanup started, or when a clause ended. -/
inductive Why
  /-- The code returned this value. -/
  | returned (v : Val := 0)
  | threw (no : Nat)
  | closing
deriving DecidableEq, Repr

/-- How a block ended. Only a plain `finally` may be cut or jump. -/
inductive Ending
  | finished | cut | jumped
deriving DecidableEq, Repr

/-- What the host answers. -/
inductive Reply
  | ok (v : Val)
  | fail (e : Err)
  /-- Not yet. A step that never ends gets this forever. -/
  | pending
deriving DecidableEq, Repr

/-- What happened, in order. Every occurrence of an error has its own number. -/
inductive Event
  /-- The run starts. A cancellation before this is one before the run. -/
  | start
  | code (label : Nat)
  /-- The caller canceled. Only the first one counts (premise P5). -/
  | cancel (reason : Err)
  /-- The runner looked, and saw it. -/
  | seen
  /-- A step starts. A shielded one gets a signal that is never aborted (rule 9). -/
  | began (step : Id) (opens shielded : Bool)
  | ended (step : Id) (reply : Reply)
  /-- The scope has to release this: a resource, or what `addFinalizer` gave it. -/
  | owned (resource scope : Id)
  /-- A release attempt starts. -/
  | release (resource scope : Id)
  | enter (block : Id) (kind : Kind)
  | clean (block : Id) (kind : Kind) (why : Why)
  | left (block : Id) (kind : Kind) (how : Ending)
  /-- The clause of this handler starts, and later is over. It gave an answer only if it
  returned. -/
  | asked (handler : Id)
  | answered (handler : Id) (why : Why := .returned)
  /-- A stop starts to close the program, up to a recovery or the whole run. -/
  | stopped (s : Stop) (to : Option Id)
  /-- The program of that recovery has closed. -/
  | closed (to : Id)
  | raised (no : Nat) (e : Err) (by_ : By)
  /-- A `catch` of the program takes this error. -/
  | caught (no : Nat)
  /-- The library catches this error, for the first time. A block (`ensuring`, `scoped`)
  catches one that leaves its body, before its cleanup runs, and each one of its cleanup.
  Whoever closes a program catches one that leaves it. The exit lists errors in this
  order (rule 5). -/
  | noticed (no : Nat)
  | settled (primary : Primary) (errors : List (Nat × Err))
deriving DecidableEq, Repr

abbrev Trace := List Event

end Cringle.Tracked
