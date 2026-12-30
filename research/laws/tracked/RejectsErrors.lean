import RejectsMore
/-! Bad runs that the second statements accepted. A second attack found them on 2026-12-28,
and T numbers are those of its report. Each has its program, so C0 can judge it. The right
run stands beside each group. -/
namespace Cringle.Tracked.Rejects
open Meets

/-! ## Rule 5: a cleanup failed after its block succeeded -/

/-- `ensuring` around a value, whose cleanup throws. -/
def spoiled (rest : List Event) : Trace :=
  [.start, .enter 0 .ensuring, .clean 0 .ensuring .returned, .raised 1 boom .code, .noticed 1,
    .left 0 .ensuring .finished] ++ rest
def spoils : Prog := .ensuring (.ret 0) (.raise boom)
def thenLine : Prog := seq spoils (.code 9)
def catchesIt : Prog := seq (.tryCatch spoils fun _ => .ret 0) (.code 9)
def whole : Err := .cleanup 0 [1]
def done (errors : List (Nat × Err) := []) : Event := .settled (.done 0) errors
#guard rejectedFor thenLine
  (spoiled [.raised 2 whole .library, .settled (.defect 2 whole) []]) = []
#guard rejectedFor catchesIt
  (spoiled [.raised 2 whole .library, .caught 2, .code 9, done]) = []
/-- T1. The caller goes on, and the exit only lists the error. -/
def t1 : Trace := spoiled [.code 9, done [(1, boom)]]
#guard rejectedFor thenLine t1 = ["C0", "C1b", "C4"]
/-- T2. The error itself is thrown. -/
def t2 : Trace := spoiled [.settled (.defect 1 boom) []]
#guard rejectedFor thenLine t2 = ["C0", "C4", "C5"]
/-- T3. `CleanupError` is thrown, and the caller goes on without a `catch`. -/
def t3 : Trace := spoiled [.raised 2 whole .library, .code 9, .settled (.defect 2 whole) []]
#guard rejectedFor thenLine t3 = ["C0", "C1b", "C5"]
/-- T4. `CleanupError` has another value, or other errors. -/
def t4 (thrown : Err) : Trace := spoiled [.raised 2 thrown .library, .settled (.defect 2 thrown) []]
#guard [.cleanup 7 [1, 1, 44], .cleanup 7 [1], .cleanup 0 [1, 1], .cleanup 0 [1, 44],
    .cleanup 0 []].all fun thrown => rejectedFor thenLine (t4 thrown) =
      ["C0", "C1b", "C4"]
/-- T5. A `catch` settled the `CleanupError`, and the exit still lists its error. -/
def t5 : Trace := spoiled [.raised 2 whole .library, .caught 2, .code 9, done [(1, boom)]]
#guard rejectedFor catchesIt t5 = ["C0", "C4"]
/-- T6. The same, and its error is the defect. -/
def t6 : Trace := spoiled [.raised 2 whole .library, .caught 2, .code 9, .settled (.defect 1 boom)
    []]
#guard rejectedFor catchesIt t6 = ["C0", "C5"]
/-- T17. One error is reported twice. -/
def t17 : Trace := spoiled [.raised 2 whole .library, .settled (.defect 2 whole) [(1, boom)]]
#guard rejectedFor thenLine t17 = ["C0", "C4"]
/-- The library throws a `CleanupError` although no cleanup failed. -/
def invented : Trace :=
  [.start, .enter 0 .ensuring, .clean 0 .ensuring .returned, .left 0 .ensuring .finished,
    .raised 1 (.cleanup 0 []) .library, .settled (.defect 1 (.cleanup 0 [])) []]
#guard rejectedFor (.ensuring (.ret 0) (.ret 0)) invented = ["C0", "C4"]

/-! ## C1b: an uncaught error is an exit -/

def rejection (rest : List Event) : Trace :=
  [.start, .began 0 false false, .ended 0 (.fail boom), .raised 1 boom .host] ++ rest
def stepThenLine : Prog := seq .host (.code 9)
#guard rejectedFor stepThenLine (rejection [.settled (.defect 1 boom) []]) = []
/-- T7. A step is rejected, and the program goes on to its next step. -/
def t7 : Trace :=
  rejection [.code 9, .began 2 false false, .ended 2 (.ok 0), .settled (.defect 1 boom) []]
#guard rejectedFor stepThenLine t7 = ["C0", "C1b", "C5"]
/-- T8. An error passes a block, and the caller of the block goes on. -/
def passes (rest : List Event) : Trace :=
  [.start, .enter 0 .ensuring, .raised 1 boom .code, .noticed 1, .clean 0 .ensuring (.threw 1),
    .left 0 .ensuring .finished] ++ rest ++ [.settled (.defect 1 boom) []]
def throwsInBlock : Prog := seq (.ensuring (.raise boom) (.ret 0)) (.code 9)
#guard rejectedFor throwsInBlock (passes []) = []
#guard rejectedFor throwsInBlock (passes [.code 9]) = ["C0", "C1b", "C4", "C5"]
/-- The cleanup itself goes on after its error, which the exit lists. -/
def goesOnInCleanup (more : List Event) : Trace :=
  [.start, .enter 0 .ensuring, .stopped failure none, .clean 0 .ensuring .closing,
    .raised 1 boom .code] ++ more ++ [.noticed 1, .left 0 .ensuring .finished,
    .settled (.stopped failure) [(1, boom)]]
def cleanupThrows : Prog := .ensuring Meets.stop (seq (.raise boom) (.code 9))
#guard rejectedFor cleanupThrows (goesOnInCleanup []) = []
#guard rejectedFor cleanupThrows (goesOnInCleanup [.code 9]) = ["C0", "C1b", "C1c", "C4"]

/-! ## C1b: a resumed caller makes a request -/

/-- T12, T13. The helper's `finally` has ended, and its caller asks. -/
def callerAsks (e : Err) : Trace :=
  resumes [.raised 1 e .library, .noticed 1] (.settled (.stopped failure) [(1, e)])
#guard [Err.refused, .unhandled].all fun e =>
  rejectedFor (callerOf (.ask 0 0)) (callerAsks e) = ["C0", "C1b"]
/-- The same with `addFinalizer`, whose scope takes the cleanup. -/
def callerAdds (rest : List Event) (after : List Event := []) : Trace :=
  [.start, .enter 0 .scope, .enter 1 .plain, .stopped failure none, .clean 1 .plain .closing,
    .code 1, .left 1 .plain .finished] ++ rest ++ [.clean 0 .scope .closing] ++ after ++
    [.left 0 .scope .finished, failed]
def adds : Prog := .scoped (callerOf (.finalizer (.ret 0)))
#guard rejectedFor adds (callerAdds []) = []
#guard rejectedFor adds (callerAdds [.owned 2 0] [.release 2 0]) = ["C0", "C1b"]

/-! ## C4: the moment at which the library catches an error -/

/-- Two releases fail. The first list is what happens after each error. -/
def twoFail (first second : List Event) (errors : List (Nat × Err)) : Trace :=
  [.start, .enter 0 .scope, .owned 1 0, .owned 2 0, .stopped failure none,
    .clean 0 .scope .closing, .release 2 0, .raised 3 boom .code] ++ first ++
    [.release 1 0, .raised 4 (.user 2) .code] ++ second ++
    [.left 0 .scope .finished, .settled (.stopped failure) errors]
def twoReleases (body : Prog) : Prog :=
  .scoped (seq (.finalizer (.raise (.user 2))) (seq (.finalizer (.raise boom)) body))
#guard rejectedFor (twoReleases Meets.stop)
  (twoFail [.noticed 3] [.noticed 4] [(3, boom), (4, .user 2)]) = []
/-- T10. The library notes both errors at the end, and lists them in that order. -/
def t10 : Trace := twoFail [] [.noticed 4, .noticed 3] [(4, .user 2), (3, boom)]
#guard rejectedFor (twoReleases Meets.stop) t10 = ["C0", "C1c", "C4"]
/-- Even in the right order, a late note is no evidence. -/
def lateNotes : Trace := twoFail [] [.noticed 3, .noticed 4] [(3, boom), (4, .user 2)]
#guard rejectedFor (twoReleases Meets.stop) lateNotes = ["C0", "C1c", "C4"]
/-- T11. The errors in a `CleanupError` are in another order. -/
def t11 (parts : List Nat) : Trace :=
  [.start, .enter 0 .scope, .owned 1 0, .owned 2 0, .clean 0 .scope .returned, .release 2 0,
    .raised 3 boom .code, .noticed 3, .release 1 0, .raised 4 (.user 2) .code, .noticed 4,
    .left 0 .scope .finished, .raised 5 (.cleanup 0 parts) .library,
    .settled (.defect 5 (.cleanup 0 parts)) []]
#guard rejectedFor (twoReleases (.ret 0)) (t11 [3, 4]) = []
#guard rejectedFor (twoReleases (.ret 0)) (t11 [4, 3]) = ["C0", "C1b", "C4"]
/-- An error is noted while it still passes a plain `finally`, and so gets an earlier place.
The right run is the one of `twoErrors`. -/
def earlyNote : Trace :=
  (play twoErrors .never).trace.flatMap fun
    | .raised 2 e by_ => [.raised 2 e by_, .noticed 2]
    | .noticed 2 => []
    | .settled p _ => [.settled p [(2, boom), (5, .user 2)]]
    | e => [e]
#guard rejectedFor twoErrors earlyNote = ["C0", "C4"]

/-! ## C4 and C5: what the exit says -/

/-- T18. Cleanup throws the abort reason after a cancellation. It is still an error of
cleanup, and rule 9 lists those beside `Cancelled`. -/
def t18 (errors : List (Nat × Err)) : Trace :=
  [.start, .enter 0 .ensuring, .began 1 false false, .cancel reason, .ended 1 (.ok 0), .seen,
    .clean 0 .ensuring .closing, .raised 2 reason .code, .noticed 2, .left 0 .ensuring .finished,
    canceledWith errors]
where canceledWith (errors : List (Nat × Err)) : Event := .settled (.cancelled reason) errors
def throwsReasonInCleanup : Prog := .ensuring .host (.raise reason)
#guard rejectedFor throwsReasonInCleanup (t18 [(2, reason)]) = []
#guard rejectedFor throwsReasonInCleanup (t18 []) = ["C0", "C4"]
/-- T14. The defect is an error that a jump had dropped. -/
def t14 (exit : Event) : Trace :=
  [.start, .enter 0 .plain, .raised 1 boom .code, .clean 0 .plain (.threw 1),
    .left 0 .plain .jumped, .code 9, exit]
def dropsError : Prog := seq (.tryFinally (.raise boom) (.ret 0) .jumps) (.code 9)
#guard rejectedFor dropsError (t14 done) = []
#guard rejectedFor dropsError (t14 (.settled (.defect 1 boom) [])) = ["C0", "C5"]
/-- T9. A program that canceled itself and returned is `Cancelled`. A trace alone cannot
show the mistake: it is the right run of another program, whose next step did not start.
With the line that `announce` adds, the two differ. -/
def t9 : Trace := [.start, .cancel reason, .code haltLabel, .seen, canceled]
#guard rejectedFor (.code haltLabel) t9 = ["C0"]
#guard (play (seq (.code haltLabel) .host) .never).trace = t9
def t9Announced (rest : List Event) : Trace :=
  [.start, .cancel reason, .code (2 * haltLabel), .code (Line.returns 0).label] ++ rest
#guard announcedFaultsIn (t9Announced [done]) = []
#guard announcedFaultsIn (t9Announced [.seen, canceled]) = ["C5"]
#guard announcedFaultsIn (t9Announced [.settled (.done 1) []]) = ["C5"]

/-! ## Recoveries, and code that does not run -/

def recoversOnce (after : List Event) : Trace :=
  [.start, .enter 0 .recovery, .stopped failure (some 0), .closed 0] ++ after ++ [done]
def recovery : Prog := .recover (fun _ => .takes) Meets.stop fun _ => .code 1
#guard rejectedFor recovery
  (recoversOnce [.enter 1 .replacement, .code 1, .left 1 .replacement .finished]) = []
/-- T15. The replacement never runs. -/
def t15 : Trace := recoversOnce []
#guard rejectedFor recovery t15 = ["C0", "C1a"]
/-- F26. The tag could not be read, and the caller goes on as if nothing had happened. -/
def tagLost : Trace := recoversOnce [.code 3]
#guard rejectedFor (seq unread (.code 3)) tagLost = ["C0", "C1a"]
/-- T16. A stop passes a recovery that takes it. Only C0 can say so: with a recovery that
passes the stop on, this is the right run. -/
def t16 : Trace :=
  [.start, .enter 0 .recovery, .stopped failure none, .left 0 .recovery .finished, failed]
#guard rejectedFor recovery t16 = ["C0"]
#guard rejectedFor (.recover (fun _ => .passes) Meets.stop fun _ => .code 1) t16 = []
/-- A cleanup or a release runs no code, or a release gets another resource. -/
def announcedRelease (line : List Event) : Trace :=
  [.start, .enter 0 .scope, .began 1 true false, .ended 1 (.ok 6), .owned 1 0,
    .clean 0 .scope (.returned 6), .release 1 0] ++ line ++ [.left 0 .scope .finished]
#guard announcedFaultsIn
  (announcedRelease [.code (Line.release 6).label, .code Line.over.label]) = []
-- It starts, and its rest does not run.
#guard announcedFaultsIn (announcedRelease [.code (Line.release 6).label]) = ["C1a"]
#guard announcedFaultsIn (announcedRelease []) = ["C1a"]
#guard announcedFaultsIn (announcedRelease [.code (Line.release 7).label]) = ["C1a"]
/-- A stop in cleanup is passed over (rule 3). -/
def announcedStop (next : List Event) : Trace :=
  [.start, .enter 0 .ensuring, .clean 0 .ensuring .returned, .code Line.cleanup.label,
    .code Line.stops.label] ++ next
#guard announcedFaultsIn (announcedStop [.raised 1 .stopInCleanup .library]) = []
#guard announcedFaultsIn (announcedStop [.left 0 .ensuring .finished]) = ["C1a", "C4"]
/-- A stop in cleanup reaches a recovery outside it. -/
def escapes : Trace :=
  [.start, .enter 0 .recovery, .enter 1 .ensuring, .clean 1 .ensuring .returned,
    .stopped failure (some 0)]
def stopsInCleanup : Prog :=
  .recover (fun _ => .takes) (.ensuring (.ret 0) Meets.stop) fun _ => .ret 0
#guard rejectedFor stopsInCleanup escapes = ["C0", "C4"]

/-! ## C3: an answer is a checkpoint (F46) -/

/-- The clause ran, and the caller canceled meanwhile. -/
def answersThen (rest : List Event) : Trace :=
  [.start, .enter 0 .handler, .asked 0, .cancel reason, .answered 0] ++ rest ++
    [.left 0 .handler .finished]
def asksOnce : Prog := .handle 0 (fun _ => .ret 0) (seq (.ask 0 0) (.code 5))
#guard rejectedFor asksOnce (answersThen [.seen] ++ [canceled]) = []
#guard rejectedFor asksOnce (answersThen [.code 5] ++ [done]) = ["C0", "C3"]

/-! ## C1c: a trace that no program has

The third attack found these on 2026-12-28. All claims of that time but C0 accepted them. -/

/-- U1. The block returned and its cleanup failed. The run says that the block was closing, so
nobody learns that a commit failed, and the caller goes on. -/
def u1 (why : Why) : Trace :=
  [.start, .enter 0 .ensuring, .code 2, .clean 0 .ensuring why, .code 1, .raised 1 boom .code,
    .noticed 1, .left 0 .ensuring .finished, .code 4, done [(1, boom)]]
def failedCommit : Prog := seq (.ensuring (.code 2) (seq (.code 1) (.raise boom))) (.code 4)
#guard rejectedFor failedCommit (u1 .closing) = ["C0", "C1b", "C1c", "C4"]
#guard rejectedFor failedCommit (u1 .returned) = ["C0", "C1b", "C4"]
/-- U2. A recovery closes its program and runs its replacement, although nothing stopped. The
rest of that program never runs. -/
def u2 : Trace :=
  [.start, .enter 0 .recovery, .code 2, .enter 1 .ensuring, .code 2, .clean 1 .ensuring .closing,
    .code 1, .left 1 .ensuring .finished, .closed 0, .enter 2 .replacement, .code 4,
    .left 2 .replacement .finished, done]
def neverStops : Prog := .recover (fun _ => .takes)
  (seq (.code 2) (seq (.ensuring (.code 2) (.code 1)) (.code 3))) fun _ => .code 4
#guard rejectedFor neverStops u2 = ["C0", "C1c"]
/-- A step ends that never began, or ends twice. -/
def endsTwice (before : List Event) : Trace :=
  [.start] ++ before ++ [.ended 0 (.ok 1), .settled (.done 1) []]
#guard rejectedFor .host (endsTwice [.began 0 false false]) = []
#guard rejectedFor .host (endsTwice []) = ["C0", "C1c"]
#guard rejectedFor .host (endsTwice [.began 0 false false, .ended 0 (.ok 1)]) = ["C0", "C1c"]
/-- An error is caught twice. -/
def caughtTwice (again : List Event) : Trace :=
  [.start, .raised 0 boom .code, .caught 0, .code 2] ++ again ++ [done]
def catchesOnce : Prog := .tryCatch (.raise boom) fun _ => .code 2
#guard rejectedFor catchesOnce (caughtTwice []) = []
#guard rejectedFor catchesOnce (caughtTwice [.caught 0, .code 2]) = ["C0", "C1b", "C1c"]
/-- A `finally` that threw is said to have reached its end. -/
def throwsInFinally (how : Ending) : Trace :=
  [.start, .enter 0 .plain, .clean 0 .plain .returned, .raised 1 boom .code, .left 0 .plain how,
    .settled (.defect 1 boom) []]
def finallyThrows : Prog := .tryFinally (.ret 0) (.raise boom) .falls
#guard rejectedFor finallyThrows (throwsInFinally .cut) = []
#guard rejectedFor finallyThrows (throwsInFinally .finished) = ["C0", "C1c", "C5"]

/-! ## After the fourth attack -/

/-- The runner looks while an error of the program is on its way, so no `catch` can take it. -/
def looksEarly : Trace :=
  [.start, .cancel reason, .raised 0 boom .code, .seen, .settled (.defect 0 boom) []]
#guard rejectedBy looksEarly = ["C3"]
/-- F50: a clause threw, and the runner has to look right after it (rule 8). -/
def clauseThrows (afterwards : List Event) : Trace :=
  [.start, .enter 0 .handler, .asked 0, .cancel reason, .raised 1 boom .code,
    .answered 0 (.threw 1)] ++ afterwards
#guard rejectedBy (clauseThrows
  [.seen, .left 0 .handler .finished, .settled (.defect 1 boom) []]) = []
#guard rejectedBy (clauseThrows
  [.caught 1, .code 5, .left 0 .handler .finished, .settled (.done 0) []]) = ["C3"]

/-- A second error takes the number of a cleanup error. A `catch` then settles both. -/
def reusesNumber (second : Id) : Trace :=
  [.start, .enter 0 .recovery, .enter 1 .ensuring, .stopped .none (some 0), .clean 1 .ensuring .closing,
    .code 1, .raised 2 boom .code, .noticed 2, .left 1 .ensuring .finished, .closed 0,
    .enter 3 .replacement, .raised second (.user 5) .code, .caught second,
    .left 3 .replacement .finished, .settled (.done 0) []]
#guard rejectedBy (reusesNumber 2) = ["C1c"]
#guard rejectedBy (reusesNumber 4) = ["C4"]

/-! ## After the attack on C0

The machine hears a cancellation only at the start of each of its steps. Each trace below has one
between two events that the machine records in the same step. -/

/-- A cancellation comes after a recovery's program has closed, and the replacement runs. -/
def cancelBeforeReplacement (middle : List Event) : Trace :=
  [.start, .enter 0 .recovery, .stopped .none (some 0), .closed 0] ++ middle ++
    [.enter 1 .replacement, .code 7, .left 1 .replacement .finished, .settled (.done 0) []]
def replacesOnce : Prog := .recover (fun _ => .takes) (.stop .none) fun _ => .code 7
#guard rejectedFor replacesOnce (cancelBeforeReplacement []) = []
#guard rejectedFor replacesOnce (cancelBeforeReplacement [.cancel reason]) = ["C0", "C1a"]
/-- A cancellation comes after the cleanup of a scope has started and before its first release. -/
def cancelBeforeRelease (middle : List Event) : Trace :=
  [.start, .enter 0 .scope, .owned 1 0, .clean 0 .scope (.returned 0)] ++ middle ++ [.release 1 0]
def releasesOnce : Prog := .scoped (.finalizer (.code 1))
#guard rejectedFor releasesOnce (cancelBeforeRelease []) = []
#guard rejectedFor releasesOnce (cancelBeforeRelease [.cancel reason]) = ["C0"]
/-- A cancellation comes between an error of the library and the note about it. -/
def cancelBeforeNote (middle : List Event) : Trace :=
  [.start, .enter 0 .plain, .stopped .none none, .clean 0 .plain .closing,
    .raised 1 .refused .library] ++ middle ++ [.noticed 1]
def asksWhileClosing : Prog := .tryFinally (.stop .none) .host .falls
#guard rejectedFor asksWhileClosing (cancelBeforeNote []) = []
#guard rejectedFor asksWhileClosing (cancelBeforeNote [.cancel reason]) = ["C0"]
/-- A cancellation comes between the start and the end of a cleanup that has nothing to release. -/
def cancelBeforeLeft (middle after : List Event) : Trace :=
  [.start, .enter 0 .scope, .clean 0 .scope (.returned 0)] ++ middle ++
    [.left 0 .scope .finished] ++ after
def releasesNothing : Prog := .scoped (.ret 0)
#guard rejectedFor releasesNothing (cancelBeforeLeft [] []) = []
#guard rejectedFor releasesNothing (cancelBeforeLeft [.cancel reason] [.seen]) = ["C0"]
/-- A cancellation comes between the end of a step that failed and the throw of its error. -/
def cancelBeforeThrow (middle : List Event) : Trace :=
  [.start, .began 0 false false, .ended 0 (.fail boom)] ++ middle ++ [.raised 1 boom .host]
#guard rejectedFor .host (cancelBeforeThrow []) = []
#guard rejectedFor .host (cancelBeforeThrow [.cancel reason]) = ["C0", "C5"]

end Cringle.Tracked.Rejects
