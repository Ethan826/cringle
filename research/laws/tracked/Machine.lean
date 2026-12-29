import Program
/-! The run of a program, one step at a time.

The stack holds what is left to do, innermost first. Closing follows Leijen
2018, section 8, figures 9 and 10:

* `Out.leave` is his `cancel_l(e)`. The target is a recovery or the whole run.
* (cancel) `F · cancel_l(e) ⟶ cancel_l(e)` drops frames without cleanup.
* (unwind) runs the `finally` of each block as it is dropped. The block is off
  the stack by then, so its cleanup does not run under it.
* (handle_d) and (protect): a clause runs above the program that asked. If the
  clause leaves, that program closes next. It is still on the stack, so there
  is no way to answer twice or to forget it, and no count `|r|`.

The open and the registration of its release are one step, as in Voigt and
others 2025, rule (try) of section 3.4.4. The rest comes from docs/design.md. -/
namespace Cringle.Tracked

/-- One piece of cleanup, and the resource it releases if there is one. -/
structure Job where
  resource : Option Id
  run : Prog

inductive Frame
  | next (k : Val → Prog)
  | handle (id : Id) (key : Nat) (clause : Val → Prog)
  /-- A clause of this handler runs. The frames down to the handler asked. -/
  | clause (handler : Id)
  | recover (id : Id) (selects : Stop → Pick) (next : Stop → Prog)
  /-- The program that a recovery runs instead. It is a block of the library (F42). -/
  | replacement (id : Id)
  | tryCatch (next : Err → Prog)
  | tryFinally (id : Id) (cleanup : Prog) (tail : Tail)
  /-- A plain `finally` runs, and `out` goes on after it. -/
  | inFinally (id : Id) (out : Out) (tail : Tail)
  /-- Another generator runs, called with `yield*`. -/
  | callee (id : Id)
  /-- JavaScript replaced a close above. The caller below stays closed, but an error
  still passes. -/
  | closedCallee (x : Exit)
  /-- Whoever closes this part, after JavaScript replaced the close. -/
  | closer (x : Exit)
  /-- `scoped` or `ensuring`, while its body runs, with what it owes. -/
  | guard (id : Id) (kind : Kind) (owed : List Job)
  /-- The same while it cleans up, with what is left and the errors so far. -/
  | cleaning (id : Id) (kind : Kind) (owed : List Job) (out : Out) (errors : List (Nat × Err))

abbrev Stack := List Frame

inductive Mode
  | ready (p : Prog)
  | run (p : Prog)
  /-- Waits for the host. `opens` is the owner and release of a new resource. -/
  | wait (step : Id) (opens : Option (Id × (Val → Prog)))
  | out (o : Out)
  | settled

structure State where
  mode : Mode
  stack : Stack := []
  fresh : Nat := 0
  aborted : Option Err := none
  errors : List (Nat × Err) := []
  /-- The errors that the library has caught, oldest first. -/
  noticed : List Nat := []
  trace : Trace := []

/-- What the world does during one step of the machine. -/
structure Input where
  cancel : Option Err := none
  reply : Reply := .ok 0
  /-- The runner itself fails when it takes a request outside cleanup. -/
  breaks : Option Err := none

/-- The result of looking down the stack from the running code. -/
inductive Sought
  | found (f : Frame) (fromCleanup : Bool)
  /-- A plain `finally` in a closing program asks for something outside itself. -/
  | refused (x : Exit)
  | nothing (fromCleanup : Bool)

/-- Finds the nearest frame that `want` takes. A clause does not see the frames
of the program that asked, down to its own handler. -/
def seek (want : Frame → Bool) (fromCleanup : Bool) (hidden : Option Id) : Stack → Sought
  | [] => .nothing fromCleanup
  | f :: k =>
    match f, hidden with
    | .cleaning .., _ => seek want true hidden k
    | .inFinally _ (.leave x) _, _ | .closer x, _ =>
      if fromCleanup then seek want fromCleanup hidden k else .refused x
    | .clause h, none => seek want fromCleanup (some h) k
    | .handle h _ _, some h' => seek want fromCleanup (if h = h' then none else hidden) k
    | _, some _ => seek want fromCleanup hidden k
    | _, none => if want f then .found f fromCleanup else seek want fromCleanup hidden k

/-- The runner looks for a cancellation only here: not in cleanup, and not in a
program that already closes. -/
def isFree (k : Stack) : Bool :=
  !k.any fun
    | .cleaning .. | .inFinally _ (.leave _) _ | .closer _ => true
    | _ => false

/-- Rule 9. Reading an error that throws is no evidence of an abort. -/
def isAbortOf (e reason : Err) : Bool :=
  e = reason || e = .abortError reason

/-- JavaScript replaces a close with a throw or a jump, and one generator goes on.
Its callers stay closed. An error passes them, up to the nearest block of the library
or the clause that it leaves, which reports it (F39, F42). -/
def remember (x : Exit) : Stack → Stack
  | [] => [.closer x]
  | f :: k =>
    match f with
    | .callee _ => f :: .closedCallee x :: remember x k
    | .closer _ => f :: k
    | .handle .. | .recover .. | .guard .. | .cleaning .. | .replacement _
    | .clause _ => .closer x :: f :: k
    | _ => f :: remember x k

namespace State

def emit (s : State) (es : List Event) : State := { s with trace := s.trace ++ es }
def go (s : State) (k : Stack) (m : Mode) : State := { s with stack := k, mode := m }
def push (s : State) (f : Frame) (p : Prog) : State := s.go (f :: s.stack) (.run p)
def leave (s : State) (x : Exit) : State := { s with mode := .out (.leave x) }

/-- The library catches an error. If nested blocks see it, the innermost one counts. -/
def notice (s : State) (no : Nat) : State :=
  if s.noticed.contains no then s else { s with noticed := s.noticed ++ [no] }.emit [.noticed no]

/-- Adds cleanup errors to those of the run, in the order in which the library caught
them (rule 5). -/
def note (s : State) (es : List (Nat × Err)) : State :=
  let s := es.foldl (fun s e => s.notice e.1) s
  { s with errors := (s.errors ++ es).mergeSort fun a b =>
      s.noticed.idxOf a.1 ≤ s.noticed.idxOf b.1 }

/-- Throws an error at this point. -/
def throw (s : State) (e : Err) (by_ : By) : State :=
  { s with mode := .out (.thrown s.fresh e), fresh := s.fresh + 1 }.emit [.raised s.fresh e by_]

/-- Refuses a request (rule 2). It is a cleanup error, and closing goes on. -/
def refuse (s : State) (x : Exit) : State :=
  ({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh .refused .library]).note
    [(s.fresh, .refused)] |>.leave x

/-- Ends the `finally` of a closing program after a block of the library, and says so
(rule 2, F36). -/
def endEarly (s : State) (x : Exit) : State :=
  ({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh .endedEarly .library]).note
    [(s.fresh, .endedEarly)] |>.leave x

/-- A checkpoint (rule 8). An error on its way out then ends the run (rule 9). -/
def look (s : State) (o : Out) : State :=
  match s.aborted, isFree s.stack, o with
  | some reason, true, .value _ => (s.emit [.seen]).leave (.cancelled reason)
  | some reason, true, .thrown no e =>
    (s.emit [.seen]).leave (if isAbortOf e reason then .cancelled reason else .defect no e)
  | _, _, _ => { s with mode := .out o }

end State
end Cringle.Tracked
