import Step
import Reading
/-! A draft of C0b, which has no proof. Ethan has not read it yet.

C0 believes what a trace says about the caller, the host and the runner. C0b compares the trace
with what they did (`Input`). -/
namespace Cringle.Tracked

/-- The reasons of the cancellations in these events. -/
def cancelsIn (t : Trace) : List Err := t.filterMap fun
  | .cancel reason => some reason
  | _ => none

/-- The answers of the host in these events, each with its step. -/
def repliesIn (t : Trace) : List (Id × Reply) := t.filterMap fun
  | .ended id reply => some (id, reply)
  | _ => none

/-- Whether the events that one step of the machine adds agree with what the world does in that
step. `past` is the trace before the step.

- The first cancellation is recorded at once, with its reason, unless the run is over. No other
  one is recorded.
- If the runner waits for a step of the host and the host answers, that answer is recorded as it
  came. No other answer is recorded.
- An error of the runner is recorded only if the runner failed, with the error that it had. If the
  runner failed, no step starts outside cleanup. -/
def followsWorld (past : Trace) (i : Input) (added : Trace) : Bool :=
  let isOver := past.any (· matches .settled ..)
  let cancels := if isOver || !(cancelsIn past).isEmpty then [] else i.cancel.toList
  let replies := match (read past).way with
    | .waits id => if i.reply = .pending then [] else [(id, i.reply)]
    | _ => []
  cancelsIn added = cancels && repliesIn added = replies && added.all fun
    | .raised _ e .runner => i.breaks = some e
    | .began _ _ false => i.breaks.isNone
    | _ => true

/-- C0b. A run records what the caller, the host and the runner did, and never changes what it
has recorded.

Limits: what the host does inside a step is not in the model. If the runner fails in cleanup, or
in a program that is closing, the machine ignores that, and C0b allows it. -/
def C0b : Prop :=
  ∀ (p : Prog) (world : List Input) (i : Input), ∃ added,
    (run p (world ++ [i])).trace = (run p world).trace ++ added ∧
      followsWorld (run p world).trace i added

/-- Whether C0b holds for each step of this run, up to `most` steps, and for a cancellation after
the last one. -/
def recordsWorld (p : Prog) (world : Nat → Input) (most : Nat) : Bool := Id.run do
  let mut s := start p
  for n in [0:most + 1] do
    let isLast := n = most || s.mode matches .settled
    let i := if isLast then { world n with cancel := some (.user 9999) } else world n
    let next := step i s
    let size := s.trace.length
    if next.trace.take size ≠ s.trace || !followsWorld s.trace i (next.trace.drop size) then
      return false
    if isLast then return true
    s := next
  return true

/-! ## What C0b refuses, with the plants A1, A2, A3 and A5 of the attack on C0 -/

namespace ClaimOfWorld

def waiting : Trace := [.start, .began 0 false false]
def reason : Err := .user 1
#guard followsWorld waiting { reply := .ok 5 } [.ended 0 (.ok 5)]
#guard followsWorld waiting { reply := .pending } []
#guard followsWorld waiting { cancel := some reason, reply := .pending } [.cancel reason]
/-- A1: the trace has another answer. -/
def otherAnswer : Trace := [.ended 0 (.ok 6)]
#guard !followsWorld waiting { reply := .ok 5 } otherAnswer
/-- A2: a cancellation is ignored. -/
def ignored : Trace := []
#guard !followsWorld waiting { cancel := some reason, reply := .pending } ignored
/-- A3: a rejection becomes a value. -/
def becomesValue : Trace := [.ended 0 (.ok 0)]
#guard !followsWorld waiting { reply := .fail reason } becomesValue
/-- A5: the reason of the cancellation is changed. -/
def otherReason : Trace := [.cancel (.abortError reason)]
#guard !followsWorld waiting { cancel := some reason, reply := .pending } otherReason
/-- A second cancellation is recorded. -/
def canceledTwice : Trace := [.cancel reason]
#guard !followsWorld (waiting ++ [.cancel reason]) { cancel := some reason, reply := .pending }
  canceledTwice
/-- The runner failed, and a step starts all the same. -/
def startsAllTheSame : Trace := [.began 0 false false]
#guard followsWorld [.start] {} startsAllTheSame
#guard !followsWorld [.start] { breaks := some reason } startsAllTheSame
/-- The trace says that the runner failed, and it did not. -/
def saysFailed : Trace := [.raised 0 reason .runner]
#guard followsWorld [.start] { breaks := some reason } saysFailed
#guard !followsWorld [.start] {} saysFailed

end ClaimOfWorld
end Cringle.Tracked
