import Meets
/-! More programs that reach the case each claim is about: the shapes of the attack on
the first statements, and what the syntax gained since. -/
namespace Cringle.Tracked.Meets

/-- All claims hold, the exit is this one, and exactly these lines of code run. -/
def ends (p : Prog) (moment : Moment) (exit : Event) (lines : List Nat) : Bool :=
  let s := play p moment
  faultsIn p s = [] && s.trace.getLast? = some exit
    && (s.trace.filterMap fun | .code n => some n | _ => none) = lines

def seq (a b : Prog) : Prog := .bind a fun _ => b
def failed (errors : List (Nat × Err) := []) : Event := .settled
    (.stopped (.failure (.user 0))) errors
def canceled (errors : List (Nat × Err) := []) : Event := .settled (.cancelled reason) errors

/-- `first` closes the program, a jump replaces that, and `rest` goes on. -/
def goesOn (first rest : Prog) : Prog := seq (.tryFinally first (.code 1) .jumps) rest

-- A1. A helper that jumps, or catches its own error, does not end the generator that goes on.
def jumps : Prog := .call (.tryFinally (.code 2) (.code 3) .jumps)
def catches : Prog := .call (.tryCatch (.raise boom) fun _ => .code 2)
#guard ends (goesOn stop (seq jumps (.code 5))) .never failed [1, 2, 3, 5]
#guard ends (goesOn stop (seq catches (.code 5))) .never failed [1, 2, 5]
#guard ends (goesOn .host (seq jumps (.code 5))) (.host 1 none) canceled [1, 2, 3, 5]
#guard ends (goesOn .host (seq catches (.code 5))) (.host 1 none) canceled [1, 2, 5]

-- A2, F41. An error was on its way before the stop, and a caller catches it.
def early (closes : Prog) : Prog :=
  seq (.tryCatch (.call (.tryFinally (.raise boom) (.tryFinally closes (.code 1) .jumps) .falls))
    fun _ => .code 5) (.code 6)
#guard ends (early stop) .never failed [1, 5, 6]
#guard ends (early .host) (.host 1 none) canceled [1, 5, 6]

-- A3. A refusal in a program that a recovery closes does not end an ordinary `finally`.
#guard ends (.tryFinally (.ret 0)
    (.recover (fun _ => .takes) (goesOn stop (.ask 0 0)) fun _ => .code 2) .falls)
  .never (.settled (.done 0) [(3, .refused)]) [1, 2]

-- A4. A program throws a value that looks like a report of the library, and catches it.
def forges (e : Err) : Prog := .tryFinally (.ret 0) (.tryCatch (.raise e) fun _ => .code 1) .falls
#guard ends (forges .refused) .never (.settled (.done 0) []) [1]
#guard ends (forges .endedEarly) .never (.settled (.done 0) []) [1]
-- It also rethrows the real one. That is a new error, and the old one was caught.
#guard ends (.tryCatch (.ensuring (.ret 0) (.raise boom)) .raise) .never
  (.settled (.defect 3 (.cleanup 0 [1])) []) []

-- F39. A cancellation or a stop closes the clause, which throws. The asker stays closed.
def asker (clause : Prog) : Prog :=
  .handle 0 (fun _ => clause) (seq (.tryCatch (.ask 0 0) fun _ => .code 1) (.code 2))
#guard ends (asker (.tryFinally .host (.raise boom) .falls)) (.host 1 none) (canceled [(3, boom)])
    []
#guard ends (asker (.tryFinally stop (.raise boom) .falls)) .never (failed [(2, boom)]) []
#guard ends (asker (.tryFinally stop (.code 3) .jumps)) .never failed [3]
-- In an ordinary run, the asker may catch it.
#guard ends (asker (.raise boom)) .never (.settled (.done 0) []) [1, 2]

-- F42. The same for the replacement of a recovery, and an ordinary run beside it.
def recovers (replacement : Prog) : Prog :=
  seq (.tryCatch (.recover (fun _ => .takes) stop fun _ => replacement) fun _ => .code 1) (.code 2)
#guard ends (recovers (.tryFinally .host (.raise boom) .falls)) (.host 1 none)
    (canceled [(4, boom)]) []
#guard ends (recovers (.tryFinally .host (.code 3) .jumps)) (.host 1 none) canceled [3]
#guard ends (recovers (.raise boom)) .never (.settled (.done 0) []) [1, 2]

-- Decision 59. The program throws the abort reason itself, in plain code and in a block.
def throwsAbort (e : Err) : Prog := seq (.code haltLabel) (.raise e)
#guard ends (throwsAbort reason) .never canceled [haltLabel]
#guard ends (.ensuring (throwsAbort reason) (.code 1)) .never canceled [haltLabel, 1]
#guard ends (throwsAbort boom) .never (.settled (.defect 0 boom) []) [haltLabel]

-- C3, the checkpoint after `ensuring` and `scoped`. The abort came in their cleanup.
#guard ends (seq (.ensuring (.ret 0) .host) (.code 5)) (.host 1 none) canceled []
#guard ends (seq (.scoped (.finalizer .host)) (.code 5)) (.host 1 none) canceled []

-- C3. Only a step in the library's cleanup gets a signal that is never aborted.
#guard shows (.ensuring .host .host) .never [.began 1 false false, .began 2 false true]

-- F26. The tag cannot be read. The error comes after cleanup, and it is thrown there.
def unread : Prog := .recover (fun _ => .throws boom) (.ensuring stop (.code 1)) fun _ => .code 2
#guard ends unread .never (.settled (.defect 2 boom) []) [1]
#guard ends (.tryCatch unread fun _ => .code 3) .never (.settled (.done 0) []) [1, 3]

-- F21. The runner fails, and the open file is still released.
#guard shows (files (.code 1)) (.breaks 2)
  [.owned 1 0, .raised 2 (.unreadable 0) .runner, .clean 0 .scope .closing, .release 1 0,
    .settled (.defect 2 (.unreadable 0)) []]
#guard ends (.tryCatch .host fun _ => .code 1) (.breaks 1) (.settled (.defect 0 (.unreadable 0)) [])
    []

-- C2b. `addFinalizer` runs in the same order as the releases.
#guard shows (.scoped (seq (.finalizer (.code 1)) (seq (.acquire fun _ =>
    .code 2) (.finalizer (.code 3))))) .never
  [.owned 1 0, .owned 2 0, .owned 3 0, .release 3 0, .code 3, .release 2 0, .code 2, .release 1 0,
    .code 1]

-- C1a. A server loops until the caller cancels. Then its file is closed.
def serve : Prog := .scoped (seq (.acquire fun _ => .code 1) (.forever .host))
#guard ends serve (.host 3 none) canceled [1]
#guard !(play serve .never).mode matches .settled
example : Stoppable serve :=
  .scoped (.bind (.acquire fun _ => .code 1) fun _ => .forever .host .host)

-- C2b. The clause of an outer handler opens something, while an inner handler and an inner scope
-- stand around the request. The resource belongs to scope 0, which the clause can see.
#guard ((play (.scoped (.handle 0 (fun _ => .acquire fun _ => .ret 0) (.scoped (.handle 1
    (fun _ => .ret 0) (.ask 0 0))))) .never).trace.filter fun
      | .owned .. | .release .. => true
      | _ => false) = [.owned 4 0, .release 4 0]

end Cringle.Tracked.Meets
