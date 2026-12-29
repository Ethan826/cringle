import Meets
/-! Bad runs that the claims must reject. Each trace is written by hand from what
a broken version of the code, or another library, did. The names say which claims
reject it. -/
namespace Cringle.Tracked.Rejects
open Meets

/-- The claims that reject a trace. -/
def rejectedBy (t : Trace) : List String :=
  [("C1a", cleansInsideOut t && cutsForAReason t && endsAfterBlock t && replacesAfterClose t),
    ("C1b", closesQuietly .byPlainFinally t && errorsLeave t), ("C2a", ownsAtOnce t),
    ("C2b", releasesInOrder t), ("C3", stopsWhenCanceled .byPlainFinally t && awaitsSteps t),
    ("C4", keepsErrors t && failsAfterSuccess t && stopsStayInCleanup t),
    ("C5", endsOrThrows t && exitIsRight t)].filterMap fun (name, ok) =>
      if ok then none else some name

def failure : Stop := .failure (.user 0)
def failed : Event := .settled (.stopped failure) []
def canceled : Event := .settled (.cancelled reason) []

/-! ## The cases of the first list -/

/-- F1. A caller resumes after its helper stopped, once its `finally` got an answer. -/
def f1 : Trace :=
  [.enter 0 .plain, .stopped failure none, .clean 0 .plain .closing, .code 1,
    .left 0 .plain .finished, .code 3, failed]
#guard rejectedBy f1 = ["C1b"]
/-- F13. A canceled program starts another step. -/
def f13 : Trace :=
  [.began 0 false false, .cancel reason, .ended 0 (.ok 0), .began 1 false false, .ended 1 (.ok 0),
    .seen, canceled]
#guard rejectedBy f13 = ["C3"]
/-- F13. An outer open receives the resource of an inner one. -/
def f13Outer : Trace :=
  [.enter 0 .scope, .began 1 true false, .ended 1 (.ok 0), .owned 9 0, .clean 0 .scope .returned,
    .release 9 0, .left 0 .scope .finished, .settled (.done 0) []]
#guard rejectedBy f13Outer = ["C2a"]
/-- F19. The program runs its own code after an abort, since it was opening something. -/
def f19 : Trace :=
  [.enter 0 .scope, .began 1 true false, .cancel reason, .ended 1 (.ok 0), .code 1, .owned 1 0,
    .seen,
    .clean 0 .scope .closing, .release 1 0, .left 0 .scope .finished, canceled]
#guard rejectedBy f19 = ["C2a", "C3"]
/-- F21. A failure in the runner leaves a program open. -/
def f21 : Trace :=
  [.enter 0 .scope, .began 1 true false, .ended 1 (.ok 0), .owned 1 0, .raised 2 (.unreadable 0)
    .runner,
    .settled (.defect 2 (.unreadable 0)) []]
#guard rejectedBy f21 = ["C1a", "C2b"]
/-- F12. The database closes before the cursor that uses it. -/
def f12 : Trace :=
  [.enter 0 .scope, .began 1 true false, .ended 1 (.ok 0), .owned 1 0, .began 2 true false, .ended 2
    (.ok 0),
    .owned 2 0, .clean 0 .scope .returned, .release 1 0, .release 2 0, .left 0 .scope .finished,
    .settled (.done 0) []]
#guard rejectedBy f12 = ["C2b"]
/-- F14. Building the release threw, and the open resource has no release. -/
def f14 : Trace :=
  [.enter 0 .scope, .began 1 true false, .ended 1 (.ok 0), .owned 1 0, .raised 2 boom .code,
    .noticed 2, .clean 0 .scope (.threw 2), .left 0 .scope .finished, .settled (.defect 2 boom) []]
#guard rejectedBy f14 = ["C2b"]
/-- F15. A recovery runs before cleanup. Both ways to record it are rejected. -/
def f15 (early : List Event) : Trace :=
  [.enter 0 .recovery, .enter 1 .ensuring, .stopped failure (some 0)] ++ early ++
    [.clean 1 .ensuring .closing, .code 1, .left 1 .ensuring .finished, .closed 0,
      .enter 3 .replacement, .left 3 .replacement .finished, .settled (.done 0) []]
#guard rejectedBy (f15 [.code 2]) = ["C1b"]
#guard rejectedBy (f15 [.closed 0, .code 2]) = ["C1a"]
#guard rejectedBy (f15 []) = []
/-- F18. An error disappears because an abort arrives during cleanup. -/
def f18 (primary : Primary) : Trace :=
  [.enter 0 .ensuring, .raised 1 boom .code, .noticed 1, .clean 0 .ensuring (.threw 1),
    .began 2 false true, .cancel reason,
    .ended 2 (.ok 0), .left 0 .ensuring .finished, .seen, .settled primary []]
#guard rejectedBy (f18 (.cancelled reason)) = ["C4", "C5"]
#guard rejectedBy (f18 (.defect 1 boom)) = []
/-- F32. The program canceled its own run and then threw inside a recovery. -/
def f32 : Trace :=
  [.enter 0 .recovery, .code 1, .cancel reason, .raised 1 boom .code, .left 0 .recovery .finished,
    canceled]
#guard rejectedBy f32 = ["C4", "C5"]

/-! ## The cases of the second list, seen in other libraries -/

/-- Effection, CAF. The caller's promise settles, and then the file opens. -/
def opensLate : Trace :=
  [.enter 0 .scope, .began 1 true false, .cancel reason, .seen, .clean 0 .scope .closing,
    .left 0 .scope .finished, canceled, .ended 1 (.ok 0)]
#guard rejectedBy opensLate = ["C1a", "C2a", "C3"]
/-- CAF. The caller's promise settles before a close has ended. -/
def closesLate : Trace :=
  [.enter 0 .ensuring, .cancel reason, .seen, .clean 0 .ensuring .closing, .began 1 false true,
    canceled,
    .ended 1 (.ok 0), .left 0 .ensuring .finished]
#guard rejectedBy closesLate = ["C1a", "C3"]
/-- Effect, Effection, CAF. A file closes while a step still runs. -/
def closesEarly : Trace :=
  [.enter 0 .scope, .began 1 true false, .ended 1 (.ok 0), .owned 1 0, .began 2 false false,
    .cancel reason, .seen,
    .clean 0 .scope .closing, .release 1 0, .left 0 .scope .finished, .ended 2 (.ok 0), canceled]
#guard rejectedBy closesEarly = ["C3"]
/-- abort-controller-x, Yieldless. The body goes on after a cancellation. -/
def goesOn : Trace :=
  [.began 0 false false, .cancel reason, .ended 0 (.ok 0), .code 1, .seen, canceled]
#guard rejectedBy goesOn = ["C3"]
/-- abort-controller-x, Effection, CAF. The error of a close replaces that of the body,
or that of an earlier close. -/
def replaces : Trace :=
  [.enter 0 .ensuring, .raised 1 boom .code, .noticed 1, .clean 0 .ensuring (.threw 1), .raised 2
    (.user 2) .code,
    .noticed 2, .left 0 .ensuring .finished, .settled (.defect 2 (.user 2)) []]
#guard rejectedBy replaces = ["C4", "C5"]
def replacesClose (errors : List (Nat × Err)) : Trace :=
  [.enter 0 .scope, .enter 1 .scope, .stopped failure none, .clean 1 .scope .closing, .raised 2 boom
    .code,
    .noticed 2, .left 1 .scope .finished, .clean 0 .scope .closing, .raised 3 boom .code,
        .noticed 3, .left 0 .scope .finished,
    .settled (.stopped failure) errors]
#guard rejectedBy (replacesClose [(3, boom)]) = ["C4"]
#guard rejectedBy (replacesClose [(3, boom), (2, boom)]) = ["C4"]
#guard rejectedBy (replacesClose [(2, boom), (3, boom)]) = []
/-- Effect, Effection, CAF. Work fails for its own reason, and the exit hides it. -/
def hides : Trace := [.began 0 false false, .cancel reason, .ended 0 (.fail boom), .seen, canceled]
#guard rejectedBy hides = ["C5"]

/-! ## Wrong answers to the questions of decision 50 -/

/-- The caller of the generator with the `catch` goes on too. -/
def callerGoesOn (label : List Event) : Trace :=
  [.start, .enter 0 .generator, .enter 1 .plain, .stopped failure none, .clean 1 .plain .closing,
    .raised 2 boom .code, .left 1 .plain .cut, .caught 2, .code 7, .left 0 .generator .finished] ++
        label ++
    [failed]
#guard rejectedBy (callerGoesOn [.code 8]) = ["C1b"] && rejectedBy (callerGoesOn []) = []
/-- A closing `finally` ends after a block, and the exit does not say so (F36). -/
def endsSilently (rest : List Event) : Trace :=
  [.start, .enter 0 .plain, .stopped failure none, .clean 0 .plain .closing, .enter 1 .ensuring,
    .clean 1 .ensuring .returned, .left 1 .ensuring .finished] ++ rest
#guard rejectedBy (endsSilently [.left 0 .plain .cut, failed]) = ["C1a"]
#guard rejectedBy (endsSilently [.code 9, .left 0 .plain .finished, failed]) = ["C1a"]
#guard rejectedBy (endsSilently
    [.raised 2 .endedEarly .library, .noticed 2, .code 9, .left 0 .plain .finished,
  .settled (.stopped failure) [(2, .endedEarly)]]) = ["C1b"]
#guard rejectedBy (endsSilently [.raised 2 .endedEarly .library, .noticed 2, .left 0 .plain .cut,
  .settled (.stopped failure) [(2, .endedEarly)]]) = []
/-- A closing `finally` throws inside `ensuring`, and the exit does not list it. -/
def lostInside : Trace :=
  [.start, .enter 0 .ensuring, .enter 1 .plain, .stopped failure none, .clean 1 .plain .closing,
    .raised 2 boom .code, .left 1 .plain .cut, .clean 0 .ensuring .closing, .left 0 .ensuring
        .finished, failed]
#guard rejectedBy lostInside = ["C4"]
/-- The reason itself was on its way out, and the exit is a defect. -/
def reasonIsDefect (primary : Primary) : Trace :=
  [.start, .enter 0 .ensuring, .raised 1 reason .code, .noticed 1, .clean 0 .ensuring (.threw 1),
    .cancel reason,
    .left 0 .ensuring .finished, .seen, .settled primary []]
#guard rejectedBy (reasonIsDefect (.defect 1 reason)) = ["C5"]
#guard rejectedBy (reasonIsDefect (.cancelled reason)) = []
/-- A cancellation replaces a failure that came first, without a recovery. -/
def replacesFailure : Trace :=
  [.start, .enter 0 .ensuring, .stopped failure none, .clean 0 .ensuring .closing, .cancel reason,
    .left 0 .ensuring .finished, canceled]
#guard rejectedBy replacesFailure = ["C5"]
/-- The next step is right after the block, and the report comes too late. -/
def reportsLate : Trace :=
  endsSilently [.code 9, .raised 2 .endedEarly .library, .noticed 2, .left 0 .plain .cut, .settled
      (.stopped failure) [(2, .endedEarly)]]
#guard rejectedBy reportsLate = ["C1a"]
-- An `ensuring` ends in an ordinary `finally`, inside the library's cleanup of a closing
-- program. Nothing ends early there. The search found a draft of C1a that was false here.
def ordinaryFinally : Prog := .ensuring stop (.tryFinally (.raise boom)
  (.bind (.ensuring (.ret 0) (.ret 0)) fun _ => .code 1) .falls)
#guard faultsIn ordinaryFinally (play ordinaryFinally .never) = []
/-- A recovery would have gone on, and the exit is still the failure. -/
def keepsRecovered (rest : List Event) : Trace :=
  [.start, .enter 0 .recovery, .stopped failure (some 0), .cancel reason, .closed 0] ++ rest
#guard rejectedBy (keepsRecovered [failed]) = ["C1a", "C3", "C5"]
#guard rejectedBy (keepsRecovered [.seen, failed]) = ["C5"]
#guard rejectedBy (keepsRecovered [.seen, canceled]) = []
-- The caller canceled before the run, and code runs.
#guard rejectedBy [.cancel reason, .start, .code 1, .settled (.done 0) []] = ["C3"]

/-! ## What the prototype does today, and one false claim -/

/-- `try { stop } finally { yield* ensuring(throws)(succeed(1)) }` loses the error. -/
def lost : Trace :=
  [.enter 0 .plain, .stopped failure none, .clean 0 .plain .closing, .enter 1 .ensuring,
    .clean 1 .ensuring (.returned 1), .raised 2 boom .code, .left 1 .ensuring .finished,
    .raised 3 (.cleanup 1 [2]) .library, .left 0 .plain .cut, failed]
#guard rejectedBy lost = ["C1a", "C4"]

/-- C3 as docs/evidence.md words it is false. The runner sees a cancellation, a
plain `finally` throws, and the program goes on after its `catch`. -/
theorem c3_as_worded_is_false : ¬ C3AsWorded := fun h =>
  absurd (h.1 (.tryCatch (.tryFinally .host (.raise boom) .falls) fun _ => .code 1)
    (List.replicate 4 { cancel := none } ++
        { cancel := some reason } :: List.replicate 6 { cancel := none })) (by decide)

end Cringle.Tracked.Rejects
