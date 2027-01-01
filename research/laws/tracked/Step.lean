import Machine
/-! The rules of the machine. `step` is total: a settled run stays settled. -/
namespace Cringle.Tracked
namespace State

/-- Opens a block. -/
def enter (s : State) (kind : Kind) (frame : Id → Frame) (body : Prog) : State :=
  ({ s with fresh := s.fresh + 1 }.emit [.enter s.fresh kind]).push (frame s.fresh) body

/-- Starts a step of the host, unless closing or a cancellation prevents it, or the
runner fails. Then the program closes, and the error is the defect. `by_` is its source. -/
def start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    (by_ : By := .runner) : State :=
  match seek (fun _ => false) false none s.stack, s.aborted, isFree s.stack, breaks with
  | .refused x, _, _, _ => s.refuse x
  | _, some _, true, _ => s.look (.value 0)
  | _, _, true, some e => (s.throw e by_).leave (.defect s.fresh e)
  | _, _, free, _ =>
    { s with mode := .wait s.fresh opens, fresh := s.fresh + 1 }.emit
      [.began s.fresh opens.isSome !free]

/-- Nobody answers a request, or no scope is around it (rule 10). Outside the library's cleanup
that ends the run as a failure of the runner does, and no `catch` of the program sees it. In that
cleanup it is an error at the point that asked. -/
def unanswered (s : State) : State :=
  if isFree s.stack then s.start (some .unhandled) none .unanswered else s.throw .unhandled .library

/-- A stop goes to the nearest recovery that takes it. In cleanup, only a
recovery inside that cleanup counts. Otherwise the stop is an error (rule 3). -/
def stop (s : State) (reason : Stop) : State :=
  let takes : Frame → Bool
    | .recover _ selects _ => selects reason ≠ .passes
    | _ => false
  match seek takes false none s.stack with
  | .refused x => s.refuse x
  | .found (.recover id ..) false =>
    (s.emit [.stopped reason (some id)]).leave (.stop reason (some id))
  | .nothing false => (s.emit [.stopped reason none]).leave (.stop reason none)
  | _ => s.throw .stopInCleanup .library

/-- Runs the clause above the program that asked: Leijen's (handle_d). -/
def ask (s : State) (key : Nat) (v : Val) : State :=
  let answers : Frame → Bool
    | .handle _ key' _ => key = key'
    | _ => false
  match seek answers false none s.stack with
  | .refused x => s.refuse x
  | .found (.handle id _ clause) _ => (s.emit [.asked id]).push (.clause id) (clause v)
  | _ => s.unanswered

/-- Gives a scope one more release, in front of the older ones. -/
def own (scope : Id) (job : Job) (k : Stack) : Stack :=
  k.map fun
    | .guard id .scope owed => .guard id .scope (if id = scope then job :: owed else owed)
    | f => f

/-- Reserves the nearest scope (rule 7), and goes on with it. -/
def reserve (s : State) (next : Id → State) : State :=
  let owns : Frame → Bool
    | .guard _ .scope _ => true
    | _ => false
  match seek owns false none s.stack with
  | .refused x => s.refuse x
  | .found (.guard id ..) _ => next id
  | _ => s.unanswered

/-- `addFinalizer`: the scope takes over the cleanup at once. -/
def finalize (s : State) (cleanup : Prog) (scope : Id) : State :=
  { s with
    mode := .out (.value 0), fresh := s.fresh + 1
    stack := own scope ⟨s.fresh, cleanup⟩ s.stack }.emit [.owned s.fresh scope]

/-- Runs the first piece of a program. -/
def begin (s : State) (breaks : Option Err) : Prog → State
  | .ret v => { s with mode := .out (.value v) }
  | .code label => { s with mode := .out (.value 0) }.emit [.code label]
  | .raise e => s.throw e .code
  | .stop reason => s.stop reason
  | .host => s.start breaks none
  | .ask key v => s.ask key v
  | .acquire release => s.reserve fun scope => s.start breaks (some (scope, release))
  | .finalizer cleanup => s.reserve (s.finalize cleanup)
  | .bind first next => s.push (.next next) first
  | .call p => s.enter .generator .callee p
  | .handle key clause body => s.enter .handler (.handle · key clause) body
  | .recover selects body next => s.enter .recovery (.recover · selects next) body
  | .tryCatch body next => s.push (.tryCatch next) body
  | .tryFinally body cleanup tail => s.enter .plain (.tryFinally · cleanup tail) body
  | .ensuring body cleanup => s.enter .ensuring (.guard · .ensuring [⟨none, cleanup⟩]) body
  | .scoped body => s.enter .scope (.guard · .scope []) body
  | .forever body => s.push (.next fun _ => .forever body) body

/-- The host answers. An open hands over ownership here, in the same step. -/
def answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog))) : Reply → State
  | .pending => s
  | .ok v =>
    let s := s.emit [.ended step (.ok v)]
    match opens with
    | none => s.look (.value v)
    | some (scope, release) =>
      ({ s with stack := own scope ⟨step, release v⟩ s.stack }.emit [.owned step scope]).look
        (.value v)
  | .fail e =>
    let s := s.emit [.ended step (.fail e)]
    match s.aborted, isFree s.stack with
    | some reason, true =>
      if isAbortOf e reason then s.look (.value 0) else (s.throw e .host).look (.thrown s.fresh e)
    | _, _ => s.throw e .host

def why : Out → Why
  | .value v => .returned v
  | .thrown no _ => .threw no
  | .leave _ => .closing

/-- A block of the library has ended. In a closing program, the code after it does not
run: the closing protocol can only answer with `return` there (F36). An error on its
way out is noted first. -/
def endBlock (s : State) (out : Out) : State :=
  match seek (fun _ => false) false none s.stack, out with
  | .refused x, .value _ => s.endEarly x
  | .refused x, .thrown no e => (s.note [(no, e)]).endEarly x
  | _, _ => s.look out

/-- Cleanup is over (rule 5). Errors after a success are thrown as one. Beside
another exit they are already noted. -/
def finish (s : State) (out : Out) (errors : List (Nat × Err)) : State :=
  match out, errors with
  | .value v, _ :: _ =>
    let whole : Err := .cleanup v (errors.map (·.1))
    if s.aborted.isSome && isFree s.stack then (s.note errors).look out
    else (s.throw whole .library).endBlock (.thrown s.fresh whole)
  | _, _ => s.endBlock out

/-- Starts the next piece of cleanup, or ends the block. -/
def tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) : State :=
  match owed with
  | [] => (s.emit [.left id kind .finished]).finish out errors
  | job :: rest =>
    (s.emit (job.resource.toList.map (.release · id))).push
      (.cleaning id kind rest out errors) job.run

/-- The code of a plain `finally` is over. What JavaScript does next depends on
how it ended (rules 1 and 2). -/
def endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) : State :=
  let kept := match out, result, tail with
    | .leave x, .thrown .., _ | .leave x, .value _, .jumps => remember x s.stack
    | _, _, _ => s.stack
  match result, tail with
  | .value _, .falls => { s with mode := .out out }.emit [.left id .plain .finished]
  | .value v, .jumps => (s.go kept (.out (.value v))).emit [.left id .plain .jumped]
  | _, _ => (s.go kept (.out result)).emit [.left id .plain .cut]

/-- An exit has closed the program of a recovery. Only now may that run (rule 6),
unless a cancellation has arrived or this is the `finally` of a closing program. If the
tag could not be read, that error is thrown now (rule 9). -/
def recovered (s : State) (id : Id) (reason : Stop) (pick : Pick) (next : Stop → Prog) : State :=
  let s := s.emit [.closed id]
  match pick, seek (fun _ => false) false none s.stack, s.aborted, isFree s.stack with
  | .throws e, _, _, _ => (s.throw e .code).endBlock (.thrown s.fresh e)
  | _, .refused x, _, _ => s.endEarly x
  | _, _, some _, true => s.look (.value 0)
  | _, _, _, _ => s.enter .replacement .replacement (next reason)

/-- Takes an outcome through one frame, which is already off the stack. -/
def pass (s : State) (o : Out) (f : Frame) : State :=
  let on := { s with mode := .out o }
  match f, o with
  | .next k, .value v => s.go s.stack (.run (k v))
  | .tryCatch next, .thrown no e => (s.emit [.caught no]).go s.stack (.run (next e))
  | .recover id selects next, .leave (.stop reason to) =>
    if to = some id then s.recovered id reason (selects reason) next
    else on.emit [.left id .recovery .finished]
  | .recover id .., _ => on.emit [.left id .recovery .finished]
  | .handle id .., _ => on.emit [.left id .handler .finished]
  | .replacement id, _ => on.emit [.left id .replacement .finished]
  | .callee id, _ => on.emit [.left id .generator .finished]
  -- The end of a clause is a checkpoint, also if it threw (rule 8), unless it was closed.
  | .clause id, .value v => (s.emit [.answered id (why o)]).look (.value v)
  | .clause id, .thrown no e => (s.emit [.answered id (why o)]).look (.thrown no e)
  | .clause id, _ => on.emit [.answered id (why o)]
  | .tryFinally id cleanup tail, _ =>
    (s.emit [.clean id .plain (why o)]).push (.inFinally id o tail) cleanup
  | .inFinally id out tail, _ => s.endFinally id out tail o
  | .closedCallee x, .value _ => s.leave x
  | .closer x, .thrown no e => (s.note [(no, e)]).leave x
  | .closer x, _ => s.leave x
  | .guard id kind owed, _ =>
    let s := match o with | .thrown no _ => s.notice no | _ => s
    (s.emit [.clean id kind (why o)]).tidy id kind owed o []
  | .cleaning id kind owed (.value v) errors, .thrown no e =>
    (s.notice no).tidy id kind owed (.value v) (errors ++ [(no, e)])
  | .cleaning id kind owed out errors, .thrown no e =>
    (s.note [(no, e)]).tidy id kind owed out errors
  | .cleaning id kind owed out errors, _ => s.tidy id kind owed out errors
  | _, _ => on

/-- The whole run ends. The abort reason counts as the abort, whoever threw it (rule 9). -/
def settle (s : State) (o : Out) : State :=
  let primary : Primary := match o with
    | .value v => .done v
    | .thrown no e =>
      match s.aborted with
      | some reason => if isAbortOf e reason then .cancelled reason else .defect no e
      | none => .defect no e
    | .leave (.defect no e) => .defect no e
    | .leave (.stop reason _) => .stopped reason
    | .leave (.cancelled reason) => .cancelled reason
  { s with mode := .settled }.emit [.settled primary s.errors]

/-- A cancellation arrives. The runner has not looked yet. -/
def hear (s : State) (cancel : Option Err) : State :=
  match s.aborted, cancel with
  | none, some reason => { s with aborted := some reason }.emit [.cancel reason]
  | _, _ => s

end State

/-- One step. The caller may cancel in any of them. In the first one, that is before the
run: no code runs (rule 8). -/
def step (i : Input) (s : State) : State :=
  match s.mode with
  | .settled => s
  | .ready p =>
    match (s.hear i.cancel).aborted with
    | some _ => (s.hear i.cancel).look (.value 0)
    | none => { s with mode := .run p }.emit [.start]
  | .run p => (s.hear i.cancel).begin i.breaks p
  | .wait id opens => (s.hear i.cancel).answer id opens i.reply
  | .out o =>
    let s := s.hear i.cancel
    match s.stack with
    | [] => s.settle o
    | f :: k => { s with stack := k }.pass o f

def start (p : Prog) : State := { mode := .ready p }

/-- The run so far. Every prefix of a run is a run, so claims about all runs
cover programs that never end. -/
def run (p : Prog) (is : List Input) : State :=
  is.foldl (fun s i => step i s) (start p)

end Cringle.Tracked
