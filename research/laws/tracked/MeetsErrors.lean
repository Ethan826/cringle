import MeetsMore
/-! Programs for what the statements gained after the second attack: the checkpoint after an
answer, `CleanupError`, the moment at which the library catches an error, and loops. -/
namespace Cringle.Tracked.Meets

/-- The run of a program that announces, with the answer 0 from every step. -/
def toldBy (p : Prog) (cancelAt : Option Nat := none) : State :=
  (List.range 60).foldl (fun s n =>
    step { cancel := if cancelAt = some n then some reason else none } s) (start (announced p))
def tells (p : Prog) (wanted : List Event) (cancelAt : Option Nat := none) : Bool :=
  let t := (toldBy p cancelAt).trace
  announcedFaultsIn t = [] && wanted.isSublist t

/-! ## The end of a clause is a checkpoint (rule 8, F46 and F50) -/

/-- The clause cancels the run and then answers. -/
def canceling : Val → Prog := fun _ => .code haltLabel
#guard ends (.handle 0 canceling (seq (.ask 0 0) (.code 5))) .never canceled [haltLabel]
-- In cleanup and in the `finally` of a closing program, the runner does not look.
#guard ends (.handle 0 canceling (.ensuring (.ret 0) (seq (.ask 0 0) (.code 5)))) .never
  canceled [haltLabel, 5]
#guard ends (.tryFinally stop (.handle 0 canceling (seq (.ask 0 0) (.code 5))) .falls) .never
  failed [haltLabel, 5]
-- The clause cancels the run and then throws. No `catch` gets the error, and it is the defect.
def cancelingThrows : Val → Prog := fun _ => seq (.code haltLabel) (.raise boom)
#guard ends (.handle 0 cancelingThrows (.tryCatch (.ask 0 0) fun _ => .code 5)) .never
  (.settled (.defect 1 boom) []) [haltLabel]
-- In cleanup the runner does not look, so there the `catch` gets it.
#guard ends (.handle 0 cancelingThrows (.ensuring (.ret 0) (.tryCatch (.ask 0 0) fun _ => .code 5)))
  .never canceled [haltLabel, 5]

/-! ## `CleanupError` (rule 5) -/

/-- Both releases fail, and the block had the value 6. -/
def twoBad : Prog :=
  .scoped (seq (.finalizer (.raise (.user 2))) (seq (.finalizer (.raise boom)) (.ret 6)))
#guard ends twoBad .never (.settled (.defect 5 (.cleanup 6 [3, 4])) []) []
#guard ends (seq (.tryCatch twoBad fun _ => .code 1) (.code 2)) .never (.settled (.done 0) [])
    [1, 2]
-- Without a `catch`, the caller does not go on.
#guard ends (seq twoBad (.code 2)) .never (.settled (.defect 5 (.cleanup 6 [3, 4])) []) []
-- A cancellation in the cleanup comes first. The exit lists the error.
#guard ends (seq (.ensuring (.ret 6) (seq .host (.raise boom))) (.code 2)) (.host 1 none)
  (canceled [(2, boom)]) []

/-! ## Announced programs -/

#guard tells (.ensuring (.ret 0) (.ret 0)) [.clean 0 .ensuring .returned, .code Line.cleanup.label]
#guard tells (.scoped (.acquire fun _ => .ret 0)) [.release 1 0, .code (Line.release 0).label]
#guard tells (.ensuring (.ret 0) stop)
  [.code Line.stops.label, .raised 1 .stopInCleanup .library]
#guard tells (.ret 3) [.code (Line.returns 3).label, .settled (.done 3) []]
-- The caller cancels just before the program returns, and the exit is still `Done`.
#guard tells (.ret 3) [.cancel reason, .code (Line.returns 3).label, .settled (.done 3) []] (some 3)

/-! ## Loops (rule 8) -/

/-- Whether a cancellation at each of the first 40 steps of the machine ends the run. -/
def alwaysEnds (p : Prog) : Bool :=
  (List.range 40).all fun n =>
    let s := play p (.machine n) 300
    s.mode matches .settled && faultsIn p s = []
/-- Whether it is still running long after a cancellation. -/
def runsOn (p : Prog) (cancelAt : Nat) : Bool :=
  let s := play p (.machine cancelAt) 2000
  !(s.mode matches .settled) && (canceledBy s.trace).isSome

/-- The usual loop of a program with effects. Its handler takes no step. -/
def asking : Prog := .handle 0 (fun _ => .ret 1) (.forever (.ask 0 0))
example : Stoppable asking := .handle 0 (fun _ => .ret 1) (.forever (.ask 0 0) (.ask 0 0))
#guard alwaysEnds asking
/-- A loop with a plain `finally` that neither jumps nor throws. It may even ask. `Stoppable`
leaves it out, and it ends all the same. -/
def tidying : Prog :=
  .handle 0 (fun _ => .ret 1) (.forever (.tryFinally .host (seq (.code 1) (.ask 0 0)) .falls))
#guard alwaysEnds tidying

-- What `Stoppable` leaves out, with a run that does not end. A `finally` in the loop jumps.
#guard runsOn (.forever (.tryFinally .host (.ret 0) .jumps)) 5
-- One throws, and a `catch` in the loop takes that.
#guard runsOn (.forever (.tryCatch (.tryFinally .host (.raise boom) .falls) fun _ => .ret 0)) 5
/-- A jump before the loop starts it after the close, and the loop only asks. -/
def revived : Prog := seq (.tryFinally .host (.ret 0) .jumps) asking
#guard runsOn revived 2
/-- The loop of the third attack. A `finally` in it stops, and an inner `finally` replaces that
close by an error, which a `catch` in the outer one takes. -/
def replacesItsClose : Prog := .forever (seq
  (.tryFinally (.ret 0) (.tryCatch (.tryFinally stop (.raise boom) .falls) fun _ => .ret 0) .falls)
  (.handle 0 (fun _ => .ret 0) (.ask 0 0)))
#guard runsOn replacesItsClose 20
/-- A cleanup asks for a clause that loops. No cancellation reaches it there. -/
def asksInCleanup : Prog := .handle 0 (fun _ => .forever .host) (.ensuring (.ret 0) (.ask 0 0))
#guard runsOn asksInCleanup 20
-- A loop of plain code meets no checkpoint.
#guard runsOn (.forever (.code 1)) 5

end Cringle.Tracked.Meets
