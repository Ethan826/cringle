import Owing
import StopsReported
/-! What an announced program and its stack look like, for the last two parts of C1a.

`announce` wraps each cleanup: one line, the cleanup, and the line `over`. `Lined` says so of all
code that an announced program can run, and `Known` of all code that waits in the stack. The
release of a resource begins with the line that has the value of its open. That value stays the
same, because every step that ends later has a higher number than the resource.

`Guarded` says what lies right above a cleanup: the frame that runs its last line, or the mark that
JavaScript replaced a close. So a value comes back to a cleanup only through its last line. -/
namespace Cringle.Tracked

/-- The end of a cleanup: its last line, and then its value. -/
def overs (v : Val) : Prog := Line.over.before (.ret v)

/-- In this program, and in all that it can go on with, each cleanup has its two lines. -/
inductive Lined : Prog → Prop
  | ret (v : Val) : Lined (.ret v)
  | code (label : Nat) : Lined (.code label)
  | raise (e : Err) : Lined (.raise e)
  | stop (s : Stop) : Lined (.stop s)
  | host : Lined .host
  | ask (key : Nat) (v : Val) : Lined (.ask key v)
  | acquire (p : Val → Prog) : (∀ v, Lined (p v)) →
      Lined (.acquire fun v => (Line.release v).around (p v))
  | finalizer {c} : Lined c → Lined (.finalizer (Line.cleanup.around c))
  | bind {p k} : Lined p → (∀ v, Lined (k v)) → Lined (.bind p k)
  | call {p} : Lined p → Lined (.call p)
  | handle {key clause p} : (∀ v, Lined (clause v)) → Lined p → Lined (.handle key clause p)
  | recover {selects p k} : Lined p → (∀ s, Lined (k s)) → Lined (.recover selects p k)
  | tryCatch {p k} : Lined p → (∀ e, Lined (k e)) → Lined (.tryCatch p k)
  | tryFinally {p c tail} : Lined p → Lined c →
      Lined (.tryFinally p (Line.cleanup.around c) tail)
  | ensuring {p c} : Lined p → Lined c → Lined (.ensuring p (Line.cleanup.around c))
  | scoped {p} : Lined p → Lined (.scoped p)
  | forever {p} : Lined p → Lined (.forever p)

theorem lined_announce (p : Prog) : Lined (announce p) := by
  induction p with
  | stop s => exact .bind (.code _) fun _ => .stop s
  | acquire release ih => exact .acquire _ ih
  | _ =>
    constructor <;> first
      | assumption
      | (intro x; rename_i ih; exact ih x)
      | (intro x; rename_i ih _; exact ih x)

theorem lined_announced (p : Prog) : Lined (announced p) :=
  .bind (lined_announce p) fun v => .bind (.code _) fun _ => .ret v

/-! ## The line of a job -/

/-- The value with which this step ended. -/
def valueOf (t : Trace) (r : Id) : Option Val :=
  t.findSome? fun
    | .ended step (.ok v) => if step = r then some v else none
    | _ => none

/-- The first line of what a block owes: a release, or another cleanup. -/
def lineOf (t : Trace) : Option Id → Line
  | none => .cleanup
  | some r => ((valueOf t r).map .release).getD .cleanup

/-- The job starts with its own line, and its resource, if it has one, has a number below `n`. -/
def Job.fits (t : Trace) (n : Nat) (job : Job) : Prop :=
  (∃ p, job.run = (lineOf t job.resource).around p ∧ Lined p) ∧ ∀ r, job.resource = some r → r < n

/-- All code that waits in a frame has the lines of its cleanups. -/
def Frame.lined (t : Trace) (n : Nat) : Frame → Prop
  | .next more => ∀ v, Lined (more v)
  | .handle _ _ answer => ∀ v, Lined (answer v)
  | .recover _ _ other => ∀ s, Lined (other s)
  | .tryCatch other => ∀ e, Lined (other e)
  | .tryFinally _ cleanup _ => ∃ p, cleanup = Line.cleanup.around p ∧ Lined p
  | .guard _ _ owed | .cleaning _ _ owed _ _ => ∀ job ∈ owed, job.fits t n
  | _ => True

/-- The steps that succeeded and the resources that the stack owes have numbers below `n`, and the
stack has the lines. -/
structure Known (t : Trace) (n : Nat) (k : Stack) : Prop where
  ended : ∀ step v, .ended step (.ok v) ∈ t → step < n
  lined : ∀ f ∈ k, f.lined t n

theorem valueOf_new {t : Trace} {n r : Nat} {k : Stack} (h : Known t n k) (new : n ≤ r) :
    valueOf t r = none := by
  refine List.findSome?_eq_none_iff.mpr fun e m => ?_
  split
  · have used := h.ended _ _ m
    split
    · rename_i same
      exact absurd (same ▸ used) (Nat.not_lt.mpr new)
    · rfl
  · rfl

theorem valueOf_snoc {t : Trace} {n r : Nat} (used : r < n) {e : Event}
    (new : ∀ step v, e = .ended step (.ok v) → n ≤ step) : valueOf (t ++ [e]) r = valueOf t r := by
  unfold valueOf
  rw [List.findSome?_append]
  have : List.findSome? (fun
      | .ended step (.ok v) => if step = r then some v else none
      | _ => none) [e] = none := by
    refine List.findSome?_eq_none_iff.mpr fun e' m => ?_
    obtain rfl := List.mem_singleton.mp m
    split
    · have new := new _ _ rfl
      split
      · rename_i same
        exact absurd used (Nat.not_lt.mpr (same ▸ new))
      · rfl
    · rfl
  rw [this, Option.or_none]

theorem Job.fits.snoc {t : Trace} {n n' : Nat} {job : Job} (h : job.fits t n) (more : n ≤ n')
    {e : Event} (new : ∀ step v, e = .ended step (.ok v) → n ≤ step) :
    job.fits (t ++ [e]) n' := by
  refine ⟨?_, fun r same => Nat.lt_of_lt_of_le (h.2 r same) more⟩
  have same : lineOf (t ++ [e]) job.resource = lineOf t job.resource := by
    cases resource : job.resource with
    | none => rfl
    | some r => simp only [lineOf, valueOf_snoc (h.2 r resource) new]
  rw [same]
  exact h.1

namespace Known

variable {t : Trace} {n n' : Nat} {k : Stack} {f : Frame}

/-- One more event. If it ends a step, that step has a new number. -/
theorem snoc (h : Known t n k) (more : n ≤ n') {e : Event}
    (new : ∀ step v, e = .ended step (.ok v) → n ≤ step ∧ step < n') :
    Known (t ++ [e]) n' k := by
  refine ⟨fun step v m => ?_, fun f m => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact Nat.lt_of_lt_of_le (h.ended _ _ m) more
    · exact (new _ _ (List.mem_singleton.mp m).symm).2
  · have := h.lined f m
    cases f <;> first
      | exact this
      | exact fun job m => (this job m).snoc more fun step v same => (new step v same).1

theorem more (h : Known t n k) (more : n ≤ n') : Known t n' k := by
  refine ⟨fun step v m => Nat.lt_of_lt_of_le (h.ended _ _ m) more, fun f m => ?_⟩
  have := h.lined f m
  cases f <;> first
    | exact this
    | exact fun job m => ⟨(this job m).1, fun r same =>
        Nat.lt_of_lt_of_le ((this job m).2 r same) more⟩

theorem cons (h : Known t n k) (top : f.lined t n) : Known t n (f :: k) :=
  ⟨h.ended, fun g m => (List.mem_cons.mp m).elim (fun same => same ▸ top) (h.lined g)⟩

theorem tail (h : Known t n (f :: k)) : Known t n k := ⟨h.ended, fun g m => h.lined g (by simp [m])⟩

theorem top (h : Known t n (f :: k)) : f.lined t n := h.lined f (by simp)

theorem own (h : Known t n k) (scope : Id) {job : Job} (fits : job.fits t n) :
    Known t n (State.own scope job k) := by
  refine ⟨h.ended, fun f m => ?_⟩
  obtain ⟨g, m', rfl⟩ := List.mem_map.mp m
  have top := h.lined g m'
  split
  · rename_i id owed
    show ∀ j ∈ if id = scope then job :: owed else owed, Job.fits t n j
    split
    · intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact fits
      · exact top j m
    · exact top
  · exact top

theorem remember (h : Known t n k) (x : Exit) : Known t n (remember x k) := by
  induction k with
  | nil => exact h.cons (f := .closer x) trivial
  | cons f k ih =>
    unfold Tracked.remember
    split
    · exact ((ih h.tail).cons (f := .closedCallee x) trivial).cons h.top
    · exact h
    all_goals first | exact h.cons (f := .closer x) trivial | exact (ih h.tail).cons h.top

end Known

/-! ## What lies above a cleanup -/

/-- A cleanup runs in the code right above this stack. -/
def isCleaning : Stack → Bool
  | .cleaning .. :: _ | .inFinally .. :: _ => true
  | .closer _ :: k => isCleaning k
  | _ => false

/-- Right above a cleanup is the frame with its last line, or the mark of a replaced close. -/
def Guarded : Stack → Prop
  | [] => True
  | f :: k => Guarded k ∧ (isCleaning k = true → f = .next overs ∨ ∃ x, f = .closer x)

theorem Guarded.push {k : Stack} (h : Guarded k) (free : isCleaning k = false) (f : Frame) :
    Guarded (f :: k) := ⟨h, by simp [free]⟩

theorem Guarded.below {f : Frame} {k : Stack} (h : Guarded (f :: k)) (other : f ≠ .next overs)
    (unmarked : ∀ x, f ≠ .closer x) : isCleaning k = false := by
  cases cleaning : isCleaning k with
  | false => rfl
  | true =>
    rcases h.2 cleaning with same | ⟨x, same⟩
    · exact absurd same other
    · exact absurd same (unmarked x)

theorem isCleaning_remember (x : Exit) (k : Stack) :
    isCleaning (remember x k) = isCleaning k := by
  cases k with
  | nil => rfl
  | cons f k => cases f <;> rfl

theorem Guarded.remember {k : Stack} (h : Guarded k) (x : Exit) : Guarded (remember x k) := by
  induction k with
  | nil => exact ⟨h, by simp [isCleaning]⟩
  | cons f k ih =>
    have below : Guarded (f :: Tracked.remember x k) :=
      ⟨ih h.1, by rw [isCleaning_remember]; exact h.2⟩
    unfold Tracked.remember
    split
    · have free := h.below (by simp) (by simp)
      exact ⟨⟨ih h.1, by rw [isCleaning_remember, free]; simp⟩, by simp [isCleaning]⟩
    · exact h
    all_goals first | exact ⟨h, fun _ => .inr ⟨x, rfl⟩⟩ | exact below

theorem isCleaning_own (scope : Id) (job : Job) (k : Stack) :
    isCleaning (State.own scope job k) = isCleaning k := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    cases f with
    | guard id kind => cases kind <;> rfl
    | closer => exact ih
    | _ => rfl

theorem Guarded.own {k : Stack} (h : Guarded k) (scope : Id) (job : Job) :
    Guarded (State.own scope job k) := by
  induction k with
  | nil => trivial
  | cons f k ih =>
    refine ⟨ih h.1, fun cleaning => ?_⟩
    have cleaning : isCleaning (State.own scope job k) = true := cleaning
    rw [isCleaning_own] at cleaning
    rcases h.2 cleaning with rfl | ⟨x, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨x, rfl⟩

/-! ## The checks -/

/-- A line comes next, if anything does. -/
def nextLine (line : Line) (future : Trace) : Bool := nextIs (· = .code line.label) future

/-- The last line of a cleanup has just run, or a scope has just started to clean up. -/
def isOver (t : Trace) : Bool := nextIs (fun
  | .code label => label = Line.over.label
  | .clean _ .scope _ => true
  | _ => false) t.reverse

/-- What `startsCleanup` asks at one event. -/
def startsRight : Check := fun past e future =>
  match e with
  | .clean _ .ensuring _ | .clean _ .plain _ => nextLine .cleanup future
  | .release r _ => nextLine (lineOf past (some r)) future
  | _ => true

/-- What `finishesCleanup` asks at one event. -/
def finishesRight (past : Trace) (e : Event) : Bool :=
  match e, (read past).layers with
  | .release .., .cleaning .. :: _ | .left .., .cleaning .. :: _ =>
    (read past).way ≠ .runs || isOver past
  | _, _ => true

def linesRight : Check := fun past e future => startsRight past e future && finishesRight past e

theorem linesRight_iff (t : Trace) :
    (∀ past e future, t = past ++ e :: future → linesRight past e future = true) ↔
      startsCleanup t = true ∧ finishesCleanup t = true := by
  have first : startsCleanup t = true ↔ _ := atEach_iff startsRight t
  have second : finishesCleanup t = true ↔ _ := atEach_iff (fun past e _ => finishesRight past e) t
  rw [first, second]
  simp only [linesRight, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun p e f s => (h p e f s).1, fun p e f s => (h p e f s).2⟩,
    fun h p e f s => ⟨h.1 p e f s, h.2 p e f s⟩⟩

/-- An event that these parts say nothing about. -/
def isSilent : Event → Bool
  | .clean _ .ensuring _ | .clean _ .plain _ | .release .. | .left .. => false
  | _ => true

theorem linesRight_silent {e : Event} (silent : isSilent e = true) (t future : Trace) :
    linesRight t e future = true := by
  cases e <;> first
    | (simp [isSilent] at silent; done)
    | rfl
    | (rename_i kind _; cases kind <;> first | rfl | simp [isSilent] at silent)

/-- An error or an exit is on its way, or the last line has run. -/
def Ended (t : Trace) : Prop := (read t).way ≠ .runs ∨ isOver t = true

theorem finishesRight_ended {t : Trace} (h : Ended t) (e : Event) : finishesRight t e = true := by
  unfold finishesRight
  split <;> simp_all [Ended] <;> (rcases h with h | h <;> simp [h])

/-- At the end of a layer, `finishesRight` asks nothing if an error or an exit goes on there, or if
the innermost layer is no cleanup. -/
theorem finishesRight_reaches {t : Trace} (h : (read t).reachEnd.way ≠ .runs ∨
    ∀ b kind out failed rest, (read t).reachEnd.layers ≠ .cleaning b kind out failed :: rest)
    (e : Event) : finishesRight t e = true := by
  by_cases runs : (read t).way = .runs
  · have none : ∀ b kind out failed rest,
        (read t).layers ≠ .cleaning b kind out failed :: rest := by
      intro b kind out failed rest layers
      have same : (read t).reachEnd = read t :=
        reachEnd_of_open (by simp [layers]) (.inl (by simp [runs, Way.error]))
      rw [same] at h
      rcases h with h | h
      · exact h runs
      · exact h _ _ _ _ _ layers
    unfold finishesRight
    split
    · exact absurd (by assumption) (none _ _ _ _ _)
    · exact absurd (by assumption) (none _ _ _ _ _)
    · rfl
  · exact finishesRight_ended (.inl runs) e

/-- This line has to come next. -/
def Due (t : Trace) (line : Line) : Prop := Owes linesRight t fun more => nextLine line more = true

theorem Due.cancel {t : Trace} {line : Line} (h : Due t line) (reason : Err) :
    Due (t ++ [.cancel reason]) line :=
  Owes.snoc h (fun more next => by simpa [nextLine, nextIs] using next)
    fun _ _ => linesRight_silent rfl _ _

theorem Due.said {t : Trace} {line : Line} (h : Due t line) :
    Fine linesRight (t ++ [.code line.label]) :=
  Owes.snoc h (fun _ _ => by simp [nextLine, nextIs]) fun _ _ => linesRight_silent rfl _ _

theorem isOver_cancel {t : Trace} (h : isOver t = true) (reason : Err) :
    isOver (t ++ [.cancel reason]) = true := by
  simpa [isOver, nextIs] using h

end Cringle.Tracked
