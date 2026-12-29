import Flight
import Step
/-! Programs that say what they are about to do. A trace alone cannot show that a cleanup
ran no code, that a stop was passed over, or that the program had returned: each of those is
also the right trace of another program. So the claims also run each program with extra
lines of code in it, and ask what follows each line. None of this uses `reads` of C0. -/
namespace Cringle.Tracked

/-- The check holds after any number of steps of any run. -/
def Always (check : Trace → Bool) : Prop :=
  ∀ (p : Prog) (world : List Input), check (run p world).trace

/-- The lines that `announce` adds. -/
inductive Line
  /-- The first line of a cleanup, or of what `addFinalizer` got. -/
  | cleanup
  /-- The first line of the release of a resource with this value. -/
  | release (v : Val)
  /-- The next thing is a stop. -/
  | stops
  /-- The whole program returns this, and does nothing more. -/
  | returns (v : Val)

/-- Odd labels. The lines that the program had get even ones. -/
def Line.label : Line → Nat
  | .cleanup => 1
  | .stops => 3
  | .release v => 4 * v + 5
  | .returns v => 4 * v + 7

def Line.before (line : Line) (p : Prog) : Prog := .bind (.code line.label) fun _ => p

def announce : Prog → Prog
  | .ret v => .ret v
  | .code label => .code (2 * label)
  | .raise e => .raise e
  | .stop s => Line.stops.before (.stop s)
  | .host => .host
  | .ask key v => .ask key v
  | .acquire release => .acquire fun v => (Line.release v).before (announce (release v))
  | .finalizer c => .finalizer (Line.cleanup.before (announce c))
  | .bind p k => .bind (announce p) fun v => announce (k v)
  | .call p => .call (announce p)
  | .handle key clause p => .handle key (fun v => announce (clause v)) (announce p)
  | .recover selects p k => .recover selects (announce p) fun s => announce (k s)
  | .tryCatch p k => .tryCatch (announce p) fun e => announce (k e)
  | .tryFinally p c tail => .tryFinally (announce p) (Line.cleanup.before (announce c)) tail
  | .ensuring p c => .ensuring (announce p) (Line.cleanup.before (announce c))
  | .scoped p => .scoped (announce p)
  | .forever p => .forever (announce p)

/-- The whole program, which also says that it returns. -/
def announced (p : Prog) : Prog :=
  .bind (announce p) fun v => (Line.returns v).before (.ret v)

/-- The check holds after any number of steps of any run of a program that announces. -/
def AlwaysAnnounced (check : Trace → Bool) : Prop :=
  ∀ (p : Prog) (world : List Input), check (run (announced p) world).trace

/-- What comes next, if anything does. The caller may cancel first. -/
def nextIs (p : Event → Bool) (future : Trace) : Bool :=
  (future.find? fun e => !(e matches .cancel _)).all p

/-- Each cleanup that starts runs its own code, and each release gets its own resource. -/
def runsCleanup : Trace → Bool :=
  atEach fun past e future =>
    let nextLine (line : Line) := nextIs (· = .code line.label) future
    match e with
    | .clean _ .ensuring _ | .clean _ .plain _ => nextLine .cleanup
    | .release r _ =>
      let value := past.findSome? fun
        | .ended step (.ok v) => if step = r then some v else none
        | _ => none
      nextLine ((value.map .release).getD .cleanup)
    | _ => true

/-- Each stop closes something, or is refused in a closing program (rule 2), or is an error
of cleanup (rule 3). -/
def reportsStops : Trace → Bool :=
  atEach fun past e future =>
    e ≠ .code Line.stops.label || nextIs (fun
      | .stopped .. | .raised _ .stopInCleanup .library => true
      | .raised _ .refused .library => isClosing past
      | _ => false) future

/-- A program that returned is `Done` with its value, unless it was closing already. -/
def endsWithValue : Trace → Bool :=
  atEach fun past e future =>
    match e with
    | .code label =>
      label < 7 || label % 4 ≠ 3 || isClosing past || nextIs (fun
        | .settled (.done v) _ => label = (Line.returns v).label
        | _ => false) future
    | _ => true

end Cringle.Tracked
