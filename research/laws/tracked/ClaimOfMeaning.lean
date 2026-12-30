import Meaning
import Step
/-! The claim that ties a trace to its program, C0. Nothing here is proved. -/
namespace Cringle.Tracked
namespace Meaning

/-- Runs each piece of cleanup, inside the library's shelter, and reports what each one
throws: together if the block had returned, and beside the exit otherwise (rule 5). -/
def cleansUp (block : Id) (out : Out) (run : Prog → Read Out) :
    List (Option Id × Prog) → Read (List (Nat × Err))
  | [] => return []
  | (resource, cleanup) :: rest => do
    if let some r := resource then atOnce (.release r block)
    let result ← part (run cleanup)
    hear
    match result, out with
    | .thrown no e, .value _ =>
      notice no
      return (no, e) :: (← cleansUp block out run rest)
    | .thrown no e, _ => note no e; cleansUp block out run rest
    | _, _ => cleansUp block out run rest

/-- The end of `ensuring` and `scoped` (rule 5). -/
def ends (around : List Around) (out : Out) (errors : List (Nat × Err)) : Read Out := do
  match out, errors with
  | .value v, _ :: _ =>
    if (← get).canceled.isSome && isOpen (← here around) then
      for (no, e) in errors do note no e
      look around out
    else endBlock around (← throws (.cleanup v (errors.map (·.1))) .library)
  | _, _ => endBlock around out

/-- Reads the events of a program, and says how it ends. Each case is one construct of
the design. `around` is what surrounds the program, innermost first. -/
def reads : Nat → List Around → Prog → Read Out
  | 0, _, _ => throw .outOfFuel
  | n + 1, around, p => do
    hear
    if (← get).left.isEmpty then throw .cut
    let now ← here around
    match p with
    | .ret v => return .value v
    | .code label => atOnce (.code label); return .value 0
    | .raise e => throws e .code
    | .stop s =>
      match takerOf s now with
      | .forbidden x => refuse x .refused
      | .nobody => throws .stopInCleanup .library
      | .wholeRun => atOnce (.stopped s none); return .leave (.stop s none)
      | .recovery id => atOnce (.stopped s (some id)); return .leave (.stop s (some id))
    | .host => host around none
    | .ask key v =>
      match handlerOf key false now with
      | .forbidden x => refuse x .refused
      | .nobody => throws .unhandled .library
      | .found (id, clause, outside) =>
        atOnce (.asked id)
        let out ← part (reads n outside (clause v))
        event (.answered id (why out))
        -- The runner looks before the program that asked goes on (rule 8). An error of the
        -- clause that is on its way out then is the defect.
        match out with
        | .leave _ => return out
        | _ => look around out
    | .acquire release =>
      match scopeOf false now with
      | .forbidden x => refuse x .refused
      | .nobody => throws .unhandled .library
      | .found scope => host around (some (scope, release))
    | .finalizer cleanup =>
      match scopeOf false now with
      | .forbidden x => refuse x .refused
      | .nobody => throws .unhandled .library
      | .found scope =>
        let id ← number
        atOnce (.owned id scope)
        modify fun page => { page with owed := (scope, id, cleanup) :: page.owed }
        return .value 0
    | .bind first next =>
      match ← reads n around first with
      | .value v => reads n around (next v)
      | out => return out
    | .call p =>
      let id ← enter .generator
      let out ← callee (reads n now p)
      event (.left id .generator .finished)
      return out
    | .handle key clause p =>
      let id ← enter .handler
      let out ← part (reads n (.handler id key clause :: now) p)
      event (.left id .handler .finished)
      return out
    | .recover selects p next =>
      let id ← enter .recovery
      match ← part (reads n (.recovery id selects :: now) p) with
      | .leave (.stop s to) =>
        if to = some id then
          event (.closed id)
          match selects s, forbids now with
          | .throws e, _ => endBlock around (← throws e .code)
          | _, some x => refuse x .endedEarly
          | _, none =>
            match ← look around (.value 0) with
            | .value _ =>
              let id ← enter .replacement
              let out ← part (reads n now (next s))
              event (.left id .replacement .finished)
              return out
            | out => return out
        else
          event (.left id .recovery .finished)
          return .leave (.stop s to)
      | out => event (.left id .recovery .finished); return out
    | .tryCatch p next =>
      match ← reads n around p with
      | .thrown no e => event (.caught no); reads n around (next e)
      | out => return out
    | .tryFinally p cleanup tail =>
      let id ← enter .plain
      let out ← reads n around p
      event (.clean id .plain (why out))
      let inside := match out with | .leave x => .closing x :: around | _ => around
      let result ← reads n inside cleanup
      -- JavaScript drops the exit if the code throws or jumps. The generator goes on.
      if let .leave x := out then
        if (result matches .thrown ..) || (result matches .value _) && tail = .jumps then
          modify fun page => { page with replaced := page.replaced <|> some x }
      match result, tail with
      | .value _, .falls => event (.left id .plain .finished); return out
      | .value _, .jumps => event (.left id .plain .jumped); return result
      | _, _ => event (.left id .plain .cut); return result
    | .ensuring p cleanup =>
      let id ← enter .ensuring
      let out ← part (reads n now p)
      hear
      noticeOut out
      atOnce (.clean id .ensuring (why out))
      let errors ← cleansUp id out (reads n (.cleanup :: now)) [(none, cleanup)]
      atOnce (.left id .ensuring .finished)
      ends around out errors
    | .scoped p =>
      let id ← enter .scope
      let out ← part (reads n (.scope id :: now) p)
      hear
      noticeOut out
      atOnce (.clean id .scope (why out))
      let owed := (← get).owed.filter (·.1 = id)
      let errors ← cleansUp id out (reads n (.cleanup :: now))
        (owed.map fun (_, r, c) => (some r, c))
      atOnce (.left id .scope .finished)
      ends around out errors
    | .forever p =>
      match ← reads n around p with
      | .value _ => reads n around (.forever p)
      | out => return out

/-- A whole run, up to the exit (rules 5, 8 and 9). -/
def readsRun (fuel : Nat) (p : Prog) : Read Unit := do
  hear
  let out ← match (← get).canceled with
    | some reason => atOnce .seen; pure (.leave (.cancelled reason))
    | none => atOnce .start; part (reads fuel [] p)
  hear
  let page ← get
  let primary : Primary := match out with
    | .value v => .done v
    | .thrown no e =>
      if page.canceled.any (isAbort e) then .cancelled (page.canceled.getD e) else .defect no e
    | .leave (.stop s _) => .stopped s
    | .leave (.cancelled reason) => .cancelled reason
    | .leave (.defect no e) => .defect no e
  -- Cleanup errors come in the order in which the library caught them.
  let errors := page.noticed.filterMap fun no => page.errors.find? (·.1 = no)
  atOnce (.settled primary errors)
  unless (← get).left.isEmpty do throw .wrong

end Meaning

/-- Whether this trace, or the whole run that it begins, is one of this program. -/
def isRunOf (fuel : Nat) (p : Prog) (t : Trace) : Bool :=
  match (Meaning.readsRun fuel p).run { left := t } with
  | .ok _ | .error .cut => true
  | .error _ => false

/-- C0. Each run does what its program says, and nothing else. Every line, step, cleanup,
release, error and result in the trace is the next one that `reads` finds in the program.

The trace itself says when the caller canceled, what each step answered and whether the runner
failed. C0 does not compare that with `world`. So a machine that records another answer and goes on
with it, or that ignores a cancellation and records none, can satisfy it.

Limits: a trace that stops early is accepted as the start of a run. C1d and C1e
say when a run has to end. No claim says that a loop goes on if nobody cancels. What the host
does inside a step is not in the trace.

C0 does not show a mistake that `reads` and the machine share, and the other claims show only
some of them. Most parts of C1a to C5 look only at the trace. Some look at the program, or at extra
lines in it, and catch some of these mistakes. If both files replaced every program by `ret 0`, no
claim would be false. A person has to read `reads` for that.

If cleanup code catches the error of a block and throws it again, `reads` lists it as a new error.
Rule 5 promises no place for an error value that is thrown twice, so there `reads` asks for more
than the design (F44, F57). -/
def C0 : Prop :=
  ∀ (p : Prog) (world : List Input), ∃ fuel, isRunOf fuel p (run p world).trace

end Cringle.Tracked
