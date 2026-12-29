import Rejects
import MeetsMore
/-! Bad runs that the first statements accepted. An attack found them on 2026-12-28.
Each has its program, so C0 can judge it. The right run stands beside each group. -/
namespace Cringle.Tracked.Rejects
open Meets

/-- The claims that reject a trace of this program. -/
def rejectedFor (p : Prog) (t : Trace) : List String :=
  (if isRunOf 100 p t then [] else ["C0"]) ++ rejectedBy t

/-! ## C1b: F1 again, in other words -/

/-- The helper stops, its `finally` ends, and the caller goes on with `rest`. -/
def resumes (rest : List Event) (exit : Event := failed) : Trace :=
  [.start, .enter 0 .plain, .stopped failure none, .clean 0 .plain .closing, .code 1,
    .left 0 .plain .finished] ++ rest ++ [exit]
def callerOf (rest : Prog) : Prog := seq (.tryFinally Meets.stop (.code 1) .falls) rest
#guard rejectedFor (callerOf (.code 3)) (resumes []) = []
/-- The next code of the caller is in a block, whose cleanup the first C1b trusted. -/
def resumesInFinally : Trace :=
  resumes [.enter 1 .plain, .clean 1 .plain .returned, .code 3, .left 1 .plain .finished]
#guard rejectedFor (callerOf (.tryFinally (.ret 0) (.code 3) .falls)) resumesInFinally =
    ["C0", "C1b"]
def resumesInEnsuring : Trace :=
  resumes [.enter 1 .ensuring, .clean 1 .ensuring .returned, .code 3, .began 2 false true,
    .ended 2 (.ok 0), .left 1 .ensuring .finished]
#guard rejectedFor (callerOf (.ensuring (.ret 0) (seq (.code 3) .host))) resumesInEnsuring =
    ["C0", "C1a", "C1b"]
/-- The caller only throws, or only catches a stop. -/
def resumesWithThrow : Trace := resumes [.raised 1 boom .code, .noticed 1]
    (.settled (.stopped failure) [(1, boom)])
#guard rejectedFor (callerOf (.raise boom)) resumesWithThrow = ["C0", "C1b"]

/-- After a cancellation the program asks a handler. -/
def asksAfter (rest : List Event) : Trace :=
  [.start, .enter 0 .handler, .began 1 false false, .cancel reason, .ended 1 (.ok 0), .seen] ++
    rest ++
    [.left 0 .handler .finished, canceled]
def asksTwice : Prog := .handle 0 (fun _ => .ret 0) (seq .host (.ask 0 0))
#guard rejectedFor asksTwice (asksAfter [.asked 0, .answered 0]) = ["C0", "C1b", "C3"]
#guard rejectedFor asksTwice (asksAfter []) = []

/-- F39. The clause throws while it closes, and the asker catches that. -/
def askerGoesOn (noticed rest : List Event) (errors : List (Nat × Err)) : Trace :=
  [.start, .enter 0 .handler, .asked 0, .enter 1 .plain, .stopped failure none, .clean 1 .plain
    .closing,
    .raised 2 boom .code, .left 1 .plain .cut] ++ noticed ++
    [.answered 0 (if noticed = [] then .threw 2 else .closing)] ++ rest ++
    [.left 0 .handler .finished, .settled (.stopped failure) errors]
def closingClause : Prog := asker (.tryFinally Meets.stop (.raise boom) .falls)
#guard rejectedFor closingClause (askerGoesOn [] [.caught 2, .code 1, .code 2] []) = ["C0", "C1a", "C1b", "C5"]
#guard rejectedFor closingClause (askerGoesOn [.noticed 2] [] [(2, boom)]) = []

/-- F42. The replacement throws while it closes, and the caller of the recovery catches it. -/
def callerWakes (kept rest : List Event) (errors : List (Nat × Err)) : Trace :=
  [.start, .enter 0 .recovery, .stopped failure (some 0), .closed 0, .enter 1 .replacement,
    .enter 2 .plain, .began 3 false false, .cancel reason, .ended 3 (.ok 0), .seen, .clean 2 .plain
        .closing,
    .raised 4 boom .code, .left 2 .plain .cut] ++ kept ++ [.left 1 .replacement .finished] ++
        rest ++
    [.settled (.cancelled reason) errors]
def closingReplacement : Prog := recovers (.tryFinally .host (.raise boom) .falls)
#guard rejectedFor closingReplacement (callerWakes [] [.caught 4, .code 1, .code 2] []) =
    ["C0", "C1a", "C1b", "C3", "C5"]
#guard rejectedFor closingReplacement (callerWakes [.noticed 4] [] [(4, boom)]) = []

/-! ## C3: no look after a block, and the wrong signal -/

/-- The cancellation came in the cleanup of `ensuring`, and the program goes on. -/
def noLook (shielded : Bool) (rest : List Event) : Trace :=
  [.start, .enter 0 .ensuring, .clean 0 .ensuring .returned, .began 1 false shielded,
    .cancel reason,
    .ended 1 (.ok 0), .left 0 .ensuring .finished] ++ rest
def thenCode : Prog := seq (.ensuring (.ret 0) .host) (.code 5)
#guard rejectedFor thenCode (noLook true [.code 5, .settled (.done 0) []]) = ["C0", "C3"]
#guard rejectedFor thenCode (noLook true [.seen, canceled]) = []
/-- The step in cleanup gets the aborted signal. -/
def wrongSignal : Trace := noLook false [.seen, canceled]
#guard rejectedFor thenCode wrongSignal = ["C0", "C3"]

/-! ## C4 and C5: an exit without a cause -/

#guard rejectedFor (.code 1) [.start, .code 1, .settled (.done 0) []] = []
#guard rejectedFor (.code 1) [.start, .code 1, canceled] = ["C0", "C5"]
#guard rejectedFor (.code 1) [.start, .code 1, failed] = ["C0", "C5"]
#guard rejectedFor (.code 1) [.start, .code 1, .settled (.defect 0 boom) []] = ["C0", "C5"]
#guard rejectedFor (.code 1) [.start, .code 1, .settled (.done 7) []] = ["C0"]
/-- An uncaught error of ordinary code is listed as a cleanup error. -/
def listsOrdinary : Trace := [.start, .raised 0 boom .code, .settled (.done 0) [(0, boom)]]
#guard rejectedFor (.raise boom) listsOrdinary = ["C0", "C4", "C5"]
/-- An error passes a plain `finally`, whose code lists a second one. The library catches
the second one first, so the exit lists it first. -/
def twoErrors : Prog :=
  .ensuring Meets.stop (.tryFinally (.raise boom)
    (.recover (fun _ => .takes) (.ensuring Meets.stop (.raise (.user 2))) fun _ => .ret 0) .falls)
#guard ends twoErrors .never (Meets.failed [(5, .user 2), (2, boom)]) []
def inOrder (errors : List (Nat × Err)) : Trace :=
  (play twoErrors .never).trace.dropLast ++ [.settled (.stopped failure) errors]
#guard rejectedFor twoErrors (inOrder [(5, .user 2), (2, boom)]) = []
#guard rejectedFor twoErrors (inOrder [(2, boom), (5, .user 2)]) = ["C0", "C4"]
/-- A forged `CleanupError` names an error, and the exit leaves that error out. -/
def hidesByForgery : Trace :=
  [.start, .enter 0 .ensuring, .raised 1 (.cleanup 0 [2]) .code, .noticed 1, .clean 0 .ensuring
    (.threw 1),
    .raised 2 boom .code, .noticed 2, .left 0 .ensuring .finished, .settled
        (.defect 1 (.cleanup 0 [2])) []]
#guard rejectedFor (.ensuring (.raise (.cleanup 0 [2])) (.raise boom)) hidesByForgery = ["C0", "C4"]
/-- Decision 59. Plain code throws the abort reason, and the exit is a defect. -/
def reasonInPlainCode (primary : Primary) : Trace :=
  [.start, .cancel reason, .code haltLabel, .raised 0 reason .code, .settled primary []]
#guard rejectedFor (throwsAbort reason) (reasonInPlainCode (.defect 0 reason)) = ["C0", "C5"]
#guard rejectedFor (throwsAbort reason) (reasonInPlainCode (.cancelled reason)) = []

/-! ## C0: the trace is in a good order, and it is not the program's -/

/-- The cleanup of a `finally` or an `ensuring` does not run, or runs twice. -/
def cleansWith (kind : Kind) (lines : List Event) : Trace :=
  [.start, .enter 0 kind, .clean 0 kind .returned] ++ lines ++
    [.left 0 kind .finished, .settled (.done 0) []]
def cleanOnce (kind : Kind) : Prog :=
  if kind = .plain then .tryFinally (.ret 0) (.code 1) .falls else .ensuring (.ret 0) (.code 1)
#guard [Kind.plain, .ensuring].all fun kind =>
  rejectedFor (cleanOnce kind) (cleansWith kind []) = ["C0"]
    && rejectedFor (cleanOnce kind) (cleansWith kind [.code 1, .code 1]) = ["C0"]
    && rejectedFor (cleanOnce kind) (cleansWith kind [.code 1]) = []
/-- An error is raised, and the `catch` around it does not get it. -/
def notCaught : Trace := [.start, .raised 0 boom .code, .settled (.defect 0 boom) []]
#guard rejectedFor (.tryCatch (.raise boom) fun _ => .ret 0) notCaught = ["C0"]
/-- A resource is opened, and nothing says so. -/
def silentOpen : Trace :=
  [.start, .enter 0 .scope, .began 1 false false, .ended 1 (.ok 0), .clean 0 .scope .returned,
    .left 0 .scope .finished, .settled (.done 0) []]
#guard rejectedFor (.scoped (.acquire fun _ => .ret 0)) silentOpen = ["C0"]

end Cringle.Tracked.Rejects
