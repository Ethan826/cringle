import Step
import Reading
/-! C0b, which TellsWorld.lean proves.

C0 believes what a trace says about the caller, the host and the runner. C0b compares the trace
with what they did (`Input`). -/
namespace Cringle.Tracked

/-- What the caller and the host did in one step of the machine, as events. `past` is the trace
before the step. The cancellation comes first. It counts if it is the first one and the run is not
over. An answer counts if the runner waits for that step of the host. -/
def told (past : Trace) (i : Input) : Trace :=
  let isOver := past.any (· matches .settled ..)
  let cancels := if isOver || (canceledBy past).isSome then [] else i.cancel.toList.map .cancel
  let replies := match (read past).way with
    | .waits id => if i.reply = .pending then [] else [.ended id i.reply]
    | _ => []
  cancels ++ replies

/-- Whether the events that one step adds agree with what the world does in that step. `calm` is
what the same step of this machine adds if the world does not make the runner fail.

- The step first records what the caller and the host did (`told`), and no other cancellation or
  answer.
- If a step of the host would start outside the library's cleanup and the runner fails, the
  failure is recorded once, with its error, and that step does not start. No other failure of the
  runner is recorded. -/
def followsWorld (past : Trace) (i : Input) (added calm : Trace) : Bool :=
  let first := told past i
  let rest := added.drop first.length
  let failures := rest.filterMap fun
    | .raised _ e .runner => some e
    | _ => none
  let startsStep := calm.any (· matches .began _ _ false)
  first.isPrefixOf added && failures = (if startsStep then i.breaks.toList else []) &&
    rest.all fun
      | .cancel _ | .ended .. => false
      | .began _ _ false => i.breaks.isNone
      | _ => true

/-- C0b. A run starts with an empty trace. Each step of the machine records the first cancellation,
if the run is not over, the answer that the runner waits for, and a failure of the runner where a
step of the host would start outside the library's cleanup. No other failure of the runner is
recorded. Nothing that is recorded changes later.

Limits: what the host does inside a step is not in the model. The machine ignores any other failure
of the runner, also one that comes with a cancellation or after it. The machine itself decides in
which of its steps a step of the host starts. If it took an empty step first and ignored a failure
there, C0b would be true, and we know of no claim that would be false. Outside the library's
cleanup, and unless the runner sees a cancellation first, a request that nobody answers or a
resource without a scope is recorded as an error from `unanswered` (rule 10). C0b does not check
such an error. C0 says which error it is and where it comes next, and C1b and C3 also refuse it in
some wrong places. In a program with a loop, no claim makes it appear. -/
def C0b : Prop :=
  ∀ p : Prog, (run p []).trace = [] ∧ ∀ (world : List Input) (i : Input), ∃ added calm,
    (run p (world ++ [i])).trace = (run p world).trace ++ added ∧
      (run p (world ++ [{ i with breaks := none }])).trace = (run p world).trace ++ calm ∧
        followsWorld (run p world).trace i added calm

/-- Whether C0b holds for each step of this run, until it settles or `most` steps are over, and
for one more step with a cancellation. -/
def recordsWorld (p : Prog) (world : Nat → Input) (most : Nat) : Bool := Id.run do
  let mut s := start p
  if s.trace ≠ [] then return false
  for n in [0:most + 1] do
    let isLast := n = most || s.mode matches .settled
    let i := if isLast then { world n with cancel := some (.user 9999) } else world n
    let next := step i s
    let calm := step { i with breaks := none } s
    let size := s.trace.length
    if next.trace.take size ≠ s.trace || calm.trace.take size ≠ s.trace ||
        !followsWorld s.trace i (next.trace.drop size) (calm.trace.drop size) then
      return false
    if isLast then return true
    s := next
  return true

/-- A world with more variety: some answers come later, and each cancellation and each failure
of the runner has an error of its own. -/
def varied (world : Nat → Input) (n : Nat) : Input :=
  { cancel := (world n).cancel.map fun _ => .user (5000 + n)
    breaks := (world n).breaks.map fun _ => .user (6000 + n)
    reply := if n % 4 = 3 then .pending else (world n).reply }

/-! ## What C0b refuses -/

namespace ClaimOfWorld

def waiting : Trace := [.start, .began 0 false false]
def reason : Err := .user 1
/-- For a step in which the runner does not fail. -/
def accepts (past : Trace) (i : Input) (added : Trace) : Bool := followsWorld past i added added

#guard accepts waiting { reply := .ok 5 } [.ended 0 (.ok 5)]
#guard accepts waiting { reply := .pending } []
#guard accepts waiting { cancel := some reason, reply := .pending } [.cancel reason]
/-- The trace has another answer (A1 of the attack on C0). -/
def otherAnswer : Trace := [.ended 0 (.ok 6)]
#guard !accepts waiting { reply := .ok 5 } otherAnswer
/-- A cancellation is ignored (A2). -/
def ignored : Trace := []
#guard !accepts waiting { cancel := some reason, reply := .pending } ignored
/-- A rejection becomes a value (A3). -/
def becomesValue : Trace := [.ended 0 (.ok 0)]
#guard !accepts waiting { reply := .fail reason } becomesValue
/-- The reason of the cancellation is changed (A5). -/
def otherReason : Trace := [.cancel (.abortError reason)]
#guard !accepts waiting { cancel := some reason, reply := .pending } otherReason
/-- A second cancellation is recorded. -/
def canceledTwice : Trace := [.cancel reason]
#guard !accepts (waiting ++ [.cancel reason]) { cancel := some reason, reply := .pending }
  canceledTwice
/-- The caller canceled before the answer was handled, and the trace has it afterwards. Then the
program would go on. -/
def hearsLate : Trace := [.ended 0 (.ok 5), .cancel reason]
#guard accepts waiting { cancel := some reason, reply := .ok 5 } hearsLate.reverse
#guard !accepts waiting { cancel := some reason, reply := .ok 5 } hearsLate
/-- An answer that has not come is recorded. -/
def answersEarly : Trace := [.ended 0 .pending]
#guard !accepts waiting { reply := .pending } answersEarly

/-- What the first step of the host adds if the runner does not fail. -/
def begins : Trace := [.began 0 false false]
def failsWith (e : Err) : Trace := [.raised 0 e .runner]
#guard followsWorld [.start] { breaks := some reason } (failsWith reason) begins
-- The runner failed. The step starts all the same, nothing is recorded, or another error is.
#guard !followsWorld [.start] { breaks := some reason } begins begins
#guard !followsWorld [.start] { breaks := some reason } [] begins
#guard !followsWorld [.start] { breaks := some reason } (failsWith (.user 2)) begins
-- The trace says that the runner failed, and it did not.
#guard !followsWorld [.start] {} (failsWith reason) begins
-- A failure is ignored where no step of the host would start, and in the library's cleanup.
#guard followsWorld [.start] { breaks := some reason } [.code 1] [.code 1]
#guard followsWorld [.start] { breaks := some reason } [.began 0 false true] [.began 0 false true]
-- The caller cancels and the runner fails in one step. Only the cancellation counts.
def canceledFirst : Trace := [.cancel reason, .seen]
#guard followsWorld [.start] { cancel := some reason, breaks := some reason } canceledFirst
  canceledFirst
#guard !followsWorld [.start] { cancel := some reason, breaks := some reason }
  (.cancel reason :: failsWith reason) canceledFirst
/-- The machine says that the runner failed at each step of the host, with an error that it has for
a request without an answer. It does the same in the step that `calm` describes. -/
def invented : Trace := failsWith .unhandled
#guard !followsWorld [.start] {} invented invented
#guard followsWorld [.start] { breaks := some .unhandled } invented begins
-- Nobody answers a request. A failure of the runner in that step is not recorded.
def nobodyAnswers : Trace := [.raised 0 .unhandled .unanswered]
#guard followsWorld [.start] {} nobodyAnswers nobodyAnswers
#guard followsWorld [.start] { breaks := some reason } nobodyAnswers nobodyAnswers
#guard !followsWorld [.start] { breaks := some reason } (failsWith reason) nobodyAnswers
-- The limit: C0b accepts a trace that leaves it out.
#guard followsWorld [.start] {} [] nobodyAnswers

end ClaimOfWorld
end Cringle.Tracked
