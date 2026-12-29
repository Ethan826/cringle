import Program
/-! How to read a trace. Nothing here knows the machine, so the claims can also
judge a trace that another program recorded. -/
namespace Cringle.Tracked

/-- Holds if `p past event future` holds at every event. -/
def atEach (p : Trace → Event → Trace → Bool) (t : Trace) : Bool :=
  (List.range t.length).all fun i =>
    match t.drop i with
    | [] => true
    | e :: future => p (t.take i) e future

/-- A block that is open, or a clause that runs for a program below it. -/
inductive Layer
  | body (block : Id) (kind : Kind)
  | cleaning (block : Id) (kind : Kind) (why : Why)
  | clause (handler : Id)
deriving DecidableEq, Repr

/-- What one event does to the open blocks, innermost first. No answer means that
the event is out of turn: blocks must clean up from the inside out, once each,
only a plain `finally` may end early, a recovery starts when all blocks in it have
closed, and a settled run has no open block. -/
def place (open_ : List Layer) : Event → Option (List Layer)
  | .enter b kind => some (.body b kind :: open_)
  | .clean b kind why =>
    match open_ with
    | .body b' kind' :: rest =>
      if b = b' ∧ kind = kind' ∧ kind.cleans then
        some (.cleaning b kind why :: rest)
      else none
    | _ => none
  | .left b kind how =>
    match open_ with
    | .body b' kind' :: rest =>
      if b = b' ∧ kind = kind' ∧ !kind.cleans then some rest else none
    | .cleaning b' kind' _ :: rest =>
      if b = b' ∧ kind = kind' ∧ (how = .finished ∨ kind = .plain) then some rest else none
    | _ => none
  | .closed b =>
    match open_ with
    | .body b' .recovery :: rest => if b = b' then some rest else none
    | _ => none
  | .asked h => some (.clause h :: open_)
  | .answered h _ =>
    match open_ with
    | .clause h' :: rest => if h = h' then some rest else none
    | _ => none
  | .settled .. => if open_ = [] then some [] else none
  | _ => some open_

def layout (t : Trace) : Option (List Layer) := t.foldlM place []

/-- Whether a cancellation has to wait: in the library's cleanup, and in a plain
`finally` of a closing program. -/
def isSheltered (t : Trace) : Bool :=
  ((layout t).getD []).any fun
    | .cleaning _ .plain why => why = .closing
    | .cleaning .. => true
    | _ => false

/-- Whether an exit is closing the program, or a part that has not closed yet. A failure
of the runner is such an exit (rule 9). -/
def isClosing (t : Trace) : Bool :=
  !atEach (fun _ e future =>
    match e with
    | .seen | .stopped _ none | .raised _ _ .runner => false
    | .stopped _ (some b) => future.contains (.closed b)
    | _ => true) t

/-- What the code that runs now can see. A clause does not see the blocks of the
program that asked, down to its own handler. -/
def visible (hidden : Option Id) : List Layer → List Layer
  | [] => []
  | layer :: rest =>
    match layer, hidden with
    | .clause h, none => visible (some h) rest
    | .body h .handler, some h' => visible (if h = h' then none else hidden) rest
    | _, some _ => visible hidden rest
    | _, none => layer :: visible none rest

/-- The scope that owns what is opened now. -/
def nearestScope (t : Trace) : Option Id :=
  (visible none ((layout t).getD [])).findSome? fun
    | .body b .scope => some b
    | _ => none

/-- What a scope still has to release, newest first. -/
def owes (scope : Id) (t : Trace) : List Id :=
  t.foldl (fun owed e =>
    match e with
    | .owned r b => if b = scope then r :: owed else owed
    | .release r _ => owed.erase r
    | _ => owed) []

def attempts (r : Id) (t : Trace) : Nat :=
  t.countP fun
    | .release r' _ => r = r'
    | _ => false

def opened (t : Trace) : List Id :=
  t.filterMap fun
    | .owned r _ => some r
    | _ => none

/-- Rule 9: the reason, or an `AbortError` that it caused. -/
def isAbortBy (reason err : Err) : Bool := err = reason || err = .abortError reason

def canceledBy (t : Trace) : Option Err :=
  t.findSome? fun
    | .cancel reason => some reason
    | _ => none

/-- The generator whose code runs now, with everything around it. A plain `finally`
is part of its generator. Every other layer is a generator of its own. -/
def generator (layers : List Layer) : List Layer :=
  layers.dropWhile fun
    | .body _ .plain | .cleaning _ .plain _ => true
    | _ => false

/-- How code outside cleanup may come back while a program closes. -/
inductive Restart
  | never
  /-- JavaScript replaced the close: a plain `finally` jumped, or a `catch` in the program
  took an error that came out of one. -/
  | byPlainFinally
deriving DecidableEq

/-- The two reports that a closing program was not allowed to go on. Only the library's
own count. A program may throw an equal value (see `By`). -/
def isRefusal (e : Err) (by_ : By) : Bool := by_ = .library && (e = .refused || e = .endedEarly)

/-- What a reader of a close keeps in mind. -/
structure Closing where
  /-- The number of open layers that were already open at the exit. -/
  old : Nat
  /-- The cleanups that started after the exit and have not ended. -/
  cleanups : List (Id × Kind) := []
  /-- The errors that a `catch` may take: they came out of a plain `finally`. -/
  thrown : List Nat := []
  /-- The generator that goes on since JavaScript replaced the close, as the number of
  layers up to it. What it calls or enters lies above it, and may run too. -/
  goesOn : Option Nat := none
  /-- Recoveries inside that take a later stop, and whose program has not closed. A
  refusal there ends only that program. -/
  inner : List Id := []

namespace Closing

/-- Plain code may run here. -/
def mayRun (c : Closing) : Bool := !c.cleanups.isEmpty || c.goesOn.isSome

/-- The library's cleanup runs here, so requests get an answer. -/
def mayAsk (c : Closing) : Bool := c.cleanups.any (·.2 ≠ .plain)

/-- The generator that runs now goes on. If one that called it already does, that stays. -/
def restart (c : Closing) (layers : List Layer) : Closing :=
  let depth := (generator layers).length
  { c with goesOn := some ((c.goesOn.map (min depth)).getD depth) }

/-- An error passes an open cleanup of a plain `finally`, or arises in a generator that
goes on. A `catch` may take it. -/
def throws (c : Closing) (no : Nat) : Closing := { c with thrown := no :: c.thrown }

end Closing

/-- After an exit, up to the point where the closed part ends:
* a step of the host starts only in the library's cleanup, and a handler or a scope from
  before the exit takes a request only there;
* code of the program runs, enters a block, throws, or makes a request that the library
  refuses, only in cleanup that started after the exit, or in the one generator that goes
  on because JavaScript replaced the close;
* neither an error nor a restart gets out of a block of the library, or out of the clause
  of a handler, that was open at the exit (F39, F42);
* the recovery that a stop selected does not end in another way.

`layers` are the open blocks. -/
def onlyCleanup (may : Restart) (to : Option Id) (layers : List Layer) (t : Trace)
    (c : Closing := { old := layers.length }) : Bool :=
  match t with
  | [] => true
  | e :: future =>
    let now := (place layers e).getD layers
    let go (c : Closing) := onlyCleanup may to now future { c with
      old := min c.old now.length
      goesOn := c.goesOn.filter fun depth => may = .byPlainFinally && depth ≤ now.length }
    let isInside (layer : Layer) := (layers.dropWhile (· ≠ layer)).length > c.old
    let leavesLibrary (c : Closing) :=
      if layers.length = c.old then { c with thrown := [], goesOn := none } else c
    match e with
    | .closed b => to = some b || go (leavesLibrary { c with inner := c.inner.erase b })
    | .answered .. => go (leavesLibrary c)
    | .clean b kind why =>
      -- A `finally` that a running generator reaches is ordinary code (rule 2).
      if kind = .plain && why ≠ .closing && c.goesOn.isSome then go c
      else go { c with cleanups := (b, kind) :: c.cleanups }
    | .left b kind how =>
      let c := { c with cleanups := c.cleanups.erase (b, kind) }
      to ≠ some b &&
        match how, kind, layers.head? with
        | .jumped, _, some (.cleaning _ _ why) =>
          let wasLeaving := !(why matches .returned _)
          go (if c.cleanups.isEmpty && (wasLeaving || c.goesOn.isSome) then c.restart now else c)
        -- The error from before the exit goes on, since a jump ended the close (F41).
        | .finished, .plain, some (.cleaning _ _ (.threw no)) =>
          go (if c.goesOn.isSome then c.throws no else c)
        | _, .plain, _ | _, .generator, _ => go c
        | _, _, _ => go (leavesLibrary c)
    | .raised no err by_ =>
      by_ ≠ .runner && c.mayRun &&
        if c.cleanups.isEmpty && c.inner.isEmpty && isRefusal err by_ then
          go { c with goesOn := none }
        else if (c.cleanups.head?.map (·.2)).getD .plain = .plain then go (c.throws no)
        else go c
    | .caught no =>
      if c.cleanups.isEmpty then c.thrown.contains no && go (c.restart now) else go c
    | .code _ | .enter .. => c.mayRun && go c
    | .stopped _ (some b) => c.mayRun && go { c with inner := b :: c.inner }
    | .began .. => c.mayAsk && go c
    | .asked h => (c.mayAsk || (c.mayRun && isInside (.body h .handler))) && go c
    | .owned _ scope => (c.mayAsk || (c.mayRun && isInside (.body scope .scope))) && go c
    | .stopped _ none | .seen => false
    | _ => go c

end Cringle.Tracked
