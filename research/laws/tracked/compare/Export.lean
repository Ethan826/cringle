import Search
/-! Writes the runs of small programs as JSON, for compare.mjs. -/
namespace Cringle.Tracked

def Small.json : Small → String
  | .ret => "[\"ret\"]" | .io => "[\"io\"]" | .fails => "[\"fails\"]" | .raise => "[\"raise\"]"
  | .throwsReason => "[\"reason\"]" | .halt => "[\"halt\"]" | .stop => "[\"stop\"]" | .ask => "[\"ask\"]"
  | .askOther => "[\"askOther\"]"
  | .works => "[\"works\"]" | .raisesTag => "[\"raisesTag\"]" | .forges => "[\"forges\"]" | .finalizer a => s!"[\"finalizer\",{a.json}]"
  | .loop a => s!"[\"loop\",{a.json}]" | .early a => s!"[\"early\",{a.json}]"
  | .goesOn w a b => s!"[\"{if w then "goesOnIo" else "goesOn"}\",{a.json},{b.json}]"
  | .unread a b => s!"[\"unread\",{a.json},{b.json}]"
  | .acquire b => s!"[\"acquire\",{b}]"
  | .seq a b => s!"[\"seq\",{a.json},{b.json}]"
  | .recover a b => s!"[\"recover\",{a.json},{b.json}]"
  | .tryCatch a b => s!"[\"catch\",{a.json},{b.json}]"
  | .tryFinally tail a b => s!"[\"{if tail = .falls then "finally" else "jump"}\",{a.json},{b.json}]"
  | .ensuring a b => s!"[\"ensuring\",{a.json},{b.json}]"
  | .scoped a => s!"[\"scoped\",{a.json}]"
  | .handle c a => s!"[\"handle\",{c.json},{a.json}]"
  | .handleOther c a => s!"[\"handleOther\",{c.json},{a.json}]"

partial def nameOf (t : Trace) : Err → String
  | .user 7777 => "abort" | .user n => s!"e{n}" | .abortError _ => "abortError"
  | .unreadable _ => "unreadable" | .stopInCleanup => "stop in cleanup" | .refused => "refused"
  | .unhandled => "unhandled" | .endedEarly => "ended early"
  | .cleanup v parts =>
    let names := parts.map fun no =>
      t.findSome? (fun | .raised no' e _ => if no = no' then some (nameOf t e) else none | _ => none)
        |>.getD "?"
    s!"cleanup({v};{",".intercalate names})"

def logOf (t : Trace) : List String := Id.run do
  let mut log := []
  let mut line := 0
  for e in t do
    if let .code n := e then
      line := n
      if n < 1000 then log := s!"c{n}" :: log
      if n ≥ receivedLabel then log := s!"c{n % receivedLabel}={n / receivedLabel - 1}" :: log
      else if n ≥ 3000 then log := s!"h{n - 3000}" :: log
    if let .began .. := e then log := s!"s{line % 1000}" :: log
  return log.reverse

def exitOf (t : Trace) : String × List String :=
  match t.getLast? with
  | some (.settled p errors) =>
    let name := match p with
      | .done v => s!"Done {v}" | .stopped s => s!"Failure {stopNo s}" | .cancelled _ => "Cancelled"
      | .defect _ e => s!"Defect {nameOf t e}"
    (name, errors.map fun (_, e) => nameOf t e)
  | _ => ("unsettled", [])

def strings (xs : List String) : String := s!"[{",".intercalate (xs.map fun x => s!"\"{x}\"")}]"

def exportUpTo (g : Grammar) (limit : Nat) : IO Unit := do
  for small in smallUpTo g limit do
    let p := g.whole small
    let loops := small.hasLoop
    let whole := play p .never 200 true
    let steps := if loops then 6 else whole.trace.countP (· matches .began ..)
    let runs := (if loops then [] else [(0, "sync", Moment.never)]) ++ (List.range steps).flatMap fun n =>
      [(n + 1, "sync", .host (n + 1) none), (n + 1, "rejecting", .host (n + 1) (some reason))]
    for (abortAt, mode, moment) in runs do
      let s := play p moment 1000 true
      -- A loop that never takes this step is not canceled, so it has no exit to compare.
      if loops && !(s.mode matches .settled) then
        if (canceledBy s.trace).isSome then throw (IO.userError s!"{small.json} runs on")
        continue
      let t := s.trace
      let (primary, errors) := exitOf t
      IO.println s!"\{\"program\":{small.json},\"isBare\":{g.isBare},\"abortAt\":{abortAt},\"mode\":\"{mode}\",\"log\":{strings (logOf t)},\"primary\":\"{primary}\",\"errors\":{strings errors}}"

end Cringle.Tracked

def main (args : List String) : IO Unit :=
  Cringle.Tracked.exportUpTo (Cringle.Tracked.grammarNamed args[1]?) ((args.head?.bind String.toNat?).getD 3)
