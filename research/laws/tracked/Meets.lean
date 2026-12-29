import Search
/-! Programs that reach the case each claim is about, so that no claim is empty.
`#guard` evaluates a check and fails the build if it is false. -/
namespace Cringle.Tracked.Meets

def boom : Err := .user 1
def stop : Prog := .stop (.failure (.user 0))
/-- Plays a program, and says whether all claims hold and the trace has these events. -/
def shows (p : Prog) (moment : Moment) (wanted : List Event) : Bool :=
  let s := play p moment
  faultsIn p s = [] && wanted.isSublist s.trace

/-- Two files, the second opened while the first is open. -/
def files (body : Prog) : Prog :=
  .scoped (.bind (.acquire fun _ => .host) fun _ => .bind (.acquire fun _ => .raise boom) fun _ =>
      body)

-- C1a: a stop closes three kinds of block from the inside out.
#guard shows (.ensuring (.tryFinally (.scoped stop) (.code 1) .falls) (.code 2)) .never
  [.clean 2 .scope .closing, .clean 1 .plain .closing, .code 1, .clean 0 .ensuring .closing,
    .code 2,
    .left 0 .ensuring .finished]

-- C1b: the helper of F1. Its `finally` asks, is refused, and the caller stays closed.
def helper : Prog := .tryFinally stop (.bind (.code 1) fun _ => .bind (.ask 0 0) fun _ => .code 2)
    .falls
def caller : Prog := .handle 0 (fun _ => .ret 0) (.bind helper fun _ => .code 3)
#guard shows caller .never [.stopped (.failure (.user 0)) none, .code 1, .raised 2 .refused
    .library]
#guard !(play caller .never).trace.contains (.code 2) && !(play caller .never).trace.contains
    (.code 3)

-- C1b, the exceptions: a throw that is caught (F8), and a jump.
def f8 : Prog := .bind (.tryCatch (.tryFinally stop (.raise boom) .falls) fun _ => .code 1) fun _ =>
    .code 2
def jump : Prog := .bind (.tryFinally stop (.code 1) .jumps) fun _ => .code 2
#guard shows f8 .never [.raised 1 boom .code, .caught 1, .code 2, .settled
    (.stopped (.failure (.user 0))) []]
#guard shows jump .never [.left 0 .plain .jumped, .code 2, .settled (.stopped (.failure (.user 0)))
    []]
#guard [f8, jump].all fun p =>
  !follow (fun before e _ _ => runsOnlyOpenCode .never before e) (play p .never).trace

-- C2a, C3: the cancellation comes while a file opens. The scope owns the file,
-- the program does not go on, and the file is released.
#guard shows (files (.code 1)) (.host 1 none)
  [.cancel reason, .ended 1 (.ok 0), .owned 1 0, .seen, .clean 0 .scope .closing, .release 1 0,
    .settled (.cancelled reason) []]

-- C2b, C4: the newest release fails, the older one still runs, and `CleanupError` is thrown.
#guard shows (files (.code 1)) .never
  [.owned 1 0, .owned 2 0, .code 1, .release 2 0, .raised 3 boom .code, .release 1 0,
    .raised 5 (.cleanup 0 [3]) .library, .settled (.defect 5 (.cleanup 0 [3])) []]
-- C2b: a handler's file belongs to the scope around the handler.
#guard shows (.scoped (.handle 0 (fun _ => .acquire fun _ => .ret 0) (.scoped (.ask 0 0)))) .never
  [.asked 1, .owned 3 0, .answered 1, .clean 2 .scope .returned, .clean 0 .scope .returned,
    .release 3 0]
-- C2b: a program that never ends is covered at every step.
def endless : Prog := .forever (.scoped (.acquire fun _ => .host))
#guard faultsIn endless (play endless .never (fuel := 300)) = ["C1e"]
  && cleansInsideOut (play endless .never (fuel := 300)).trace
  && attempts 1 (play endless .never (fuel := 300)).trace = 1

-- C3: a program that cancels itself and returns is `Done`. Returning is no checkpoint.
#guard shows (.code haltLabel) .never [.cancel reason, .settled (.done 0) []]

-- C4: F18. The block threw, its cleanup failed, and the abort came meanwhile.
#guard shows (.ensuring (.raise boom) (.bind .host fun _ => .raise (.user 2))) (.host 1 none)
  [.raised 1 boom .code, .cancel reason, .raised 3 (.user 2) .code, .settled (.defect 1 boom)
    [(3, .user 2)]]
-- C4: an error of `ensuring` in the `finally` of a closing program is reported.
#guard shows (.tryFinally stop (.ensuring (.ret 1) (.raise boom)) .falls) .never
  [.raised 2 boom .code, .raised 3 (.cleanup 1 [2]) .library,
    .settled (.stopped (.failure (.user 0))) [(3, .cleanup 1 [2]), (4, .endedEarly)]]
-- C4: an error that a closing `finally` throws passes `ensuring`. The exit lists it.
#guard shows (.ensuring (.tryFinally stop (.raise boom) .falls) (.ret 0)) .never
  [.raised 2 boom .code, .settled (.stopped (.failure (.user 0))) [(2, boom)]]

-- C1a: after the first block in a closing `finally`, the rest does not run (F36).
def ended (block : Prog) : Prog := .tryFinally stop (.bind block fun _ => .code 9) .falls
def endsEarly (block : Prog) : Bool :=
  let t := (play (ended block) .never).trace
  faultsIn (ended block) (play (ended block) .never) = [] && !t.contains (.code 9) &&
    t.any fun | .settled _ [(_, .endedEarly)] => true | _ => false
#guard endsEarly (.ensuring (.ret 0) (.code 1)) && endsEarly (.scoped (.ret 0))
#guard endsEarly (.recover (fun _ => .takes) stop fun _ => .code 9)
-- A recovery that has nothing to recover does not end it.
#guard shows (ended (.recover (fun _ => .takes) (.ret 0) fun _ => .code 1)) .never
  [.code 9, .settled (.stopped (.failure (.user 0))) []]

-- C1b: only the generator with the `catch` or the jump goes on.
def called (p : Prog) : Prog := .bind (.call (.bind p fun _ => .code 7)) fun _ => .code 8
def restartsOnly (p : Prog) : Bool :=
  let t := (play (called p) .never).trace
  faultsIn (called p) (play (called p) .never) = [] && t.contains (.code 7) && !t.contains (.code 8)
#guard restartsOnly f8 && restartsOnly jump

-- C3: a cancellation before the run. No code runs.
#guard (play (.code 1) (.machine 0)).trace =
    [.cancel reason, .seen, .settled (.cancelled reason) []]

-- C5: both kinds of abort, and three errors that are none.
def rejects (e : Err) : Primary × List (Nat × Err) :=
  match (play (.tryCatch .host fun _ => .code 1) (.host 1 (some e))).trace.getLast? with
  | some (.settled primary errors) => (primary, errors)
  | _ => (.done 0, [])
#guard rejects reason = (.cancelled reason, [])
#guard rejects (.abortError reason) = (.cancelled reason, [])
#guard rejects boom = (.defect 1 boom, [])
#guard rejects (.abortError boom) = (.defect 1 (.abortError boom), [])
#guard rejects (.unreadable 1) = (.defect 1 (.unreadable 1), [])

-- C5: the reason itself was on its way out when the abort came.
#guard shows (.ensuring (.raise reason) .host) (.host 1 none)
  [.clean 0 .ensuring (.threw 1), .cancel reason, .seen, .settled (.cancelled reason) []]
-- C5: the program had failed before the cancellation. A recovery changes the exit.
#guard shows (.ensuring stop .host) (.host 1 none)
  [.stopped (.failure (.user 0)) none, .cancel reason, .settled (.stopped (.failure (.user 0))) []]
#guard shows (.recover (fun _ => .takes) (.ensuring stop .host) fun _ => .code 1) (.host 1 none)
  [.stopped (.failure (.user 0)) (some 0), .cancel reason, .closed 0, .seen,
    .settled (.cancelled reason) []]

#eval search wide 2

end Cringle.Tracked.Meets
