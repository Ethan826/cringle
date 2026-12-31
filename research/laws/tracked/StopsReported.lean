import ChecksAhead
import Announce
/-! No stop is passed over in silence, for the fourth part of C4.

`announce` puts a line with the label 3 before each stop. Labels of the program itself are even,
and the other lines that `announce` adds have other odd labels. So `Tells`: in all code that an
announced program can ever run, the label 3 stands only right before a stop. The stop then
follows in two steps, in which the caller can cancel and nothing else is recorded. -/
namespace Cringle.Tracked

/-- In this program, and in all that it can go on with, the line comes only before a stop. -/
inductive Tells : Prog → Prop
  | line (s : Stop) : Tells (.bind (.code Line.stops.label) fun _ => .stop s)
  | code {label : Nat} (other : label ≠ Line.stops.label) : Tells (.code label)
  | ret (v : Val) : Tells (.ret v)
  | raise (e : Err) : Tells (.raise e)
  | stop (s : Stop) : Tells (.stop s)
  | host : Tells .host
  | ask (key : Nat) (v : Val) : Tells (.ask key v)
  | acquire {release} : (∀ v, Tells (release v)) → Tells (.acquire release)
  | finalizer {c} : Tells c → Tells (.finalizer c)
  | bind {p k} : Tells p → (∀ v, Tells (k v)) → Tells (.bind p k)
  | call {p} : Tells p → Tells (.call p)
  | handle {key clause p} : (∀ v, Tells (clause v)) → Tells p → Tells (.handle key clause p)
  | recover {selects p k} : Tells p → (∀ s, Tells (k s)) → Tells (.recover selects p k)
  | tryCatch {p k} : Tells p → (∀ e, Tells (k e)) → Tells (.tryCatch p k)
  | tryFinally {p c tail} : Tells p → Tells c → Tells (.tryFinally p c tail)
  | ensuring {p c} : Tells p → Tells c → Tells (.ensuring p c)
  | scoped {p} : Tells p → Tells (.scoped p)
  | forever {p} : Tells p → Tells (.forever p)

theorem Tells.around {p : Prog} (h : Tells p) (line : Line)
    (other : line.label ≠ Line.stops.label) : Tells (line.around p) :=
  .bind (.code other) fun _ => .bind h fun v => .bind (.code (by simp [Line.label])) fun _ => .ret v

theorem tells_announce (p : Prog) : Tells (announce p) := by
  induction p with
  | code label => exact .code (by simp only [Line.label]; omega)
  | stop s => exact .line s
  | acquire release ih =>
    exact .acquire fun v => (ih v).around _ (by simp only [Line.label]; omega)
  | finalizer c ih => exact .finalizer (ih.around _ (by simp [Line.label]))
  | tryFinally p c tail ih ih' => exact .tryFinally ih (ih'.around _ (by simp [Line.label]))
  | ensuring p c ih ih' => exact .ensuring ih (ih'.around _ (by simp [Line.label]))
  | _ =>
    constructor <;> first
      | assumption
      | (intro x; rename_i ih; exact ih x)
      | (intro x; rename_i ih _; exact ih x)

theorem tells_announced (p : Prog) : Tells (announced p) :=
  .bind (tells_announce p) fun v => .bind (.code (by simp only [Line.label]; omega)) fun _ =>
    .ret v

/-- All code that waits in a frame tells its stops. -/
def Frame.tells : Frame → Prop
  | .next more => ∀ v, Tells (more v)
  | .handle _ _ answer => ∀ v, Tells (answer v)
  | .recover _ _ other => ∀ s, Tells (other s)
  | .tryCatch other => ∀ e, Tells (other e)
  | .tryFinally _ cleanup _ => Tells cleanup
  | .guard _ _ owed | .cleaning _ _ owed _ _ => ∀ job ∈ owed, Tells job.run
  | _ => True

def StackTells (k : Stack) : Prop := ∀ f ∈ k, f.tells

theorem StackTells.cons {f : Frame} {k : Stack} (top : f.tells) (h : StackTells k) :
    StackTells (f :: k) := by
  intro g m
  rcases List.mem_cons.mp m with rfl | m
  · exact top
  · exact h g m

theorem stackTells_own {k : Stack} (h : StackTells k) (scope : Id) {job : Job}
    (tells : Tells job.run) : StackTells (State.own scope job k) := by
  intro f m
  obtain ⟨g, m', rfl⟩ := List.mem_map.mp m
  have top := h g m'
  cases g with
  | guard id kind owed =>
    cases kind with
    | «scope» =>
      show ∀ j ∈ if id = scope then job :: owed else owed, Tells j.run
      split
      · intro j m
        rcases List.mem_cons.mp m with rfl | m
        · exact tells
        · exact top j m
      · exact top
    | _ => exact top
  | _ => exact top

theorem stackTells_remember {k : Stack} (h : StackTells k) (x : Exit) :
    StackTells (remember x k) := by
  induction k with
  | nil => exact .cons (f := .closer x) trivial h
  | cons f k ih =>
    have top := h f (by simp)
    have ih := ih fun g m => h g (by simp [m])
    unfold remember
    split
    · exact .cons top (.cons (f := .closedCallee x) trivial ih)
    · exact h
    all_goals first | exact .cons (f := .closer x) trivial h | exact .cons top ih

/-! ## The trace -/

/-- What `reportsStops` asks at one event. -/
def isReported (before : Now) (e : Event) (_ : Now) (future : Trace) : Bool :=
  e ≠ .code Line.stops.label || nextIs (fun
    | .stopped .. | .raised _ .stopInCleanup .library => true
    | .raised _ .refused .library => (closedBy before.layers).isSome
    | _ => false) future

/-- Each announced stop has been reported, whatever comes later. -/
def AllReported (t : Trace) : Prop :=
  ∀ more, follow isReported more (read t) = true → reportsStops (t ++ more) = true

theorem AllReported.now {t : Trace} (h : AllReported t) : reportsStops t = true := by
  simpa using h [] rfl

theorem AllReported.snoc {t : Trace} (h : AllReported t) {e : Event}
    (other : e ≠ .code Line.stops.label) : AllReported (t ++ [e]) := by
  intro more next
  rw [List.append_assoc]
  refine h _ ?_
  rw [read_snoc] at next
  show (isReported _ e _ more && follow isReported more _) = true
  rw [show isReported ((read t).before e) e _ more = true by simp [isReported, other]]
  exact next

/-- The last line announced a stop, and only a cancellation has come since. -/
def IsDueStop (t : Trace) : Prop :=
  ∃ old cancels, t = old ++ .code Line.stops.label :: cancels ∧ AllReported old ∧
    (∀ e ∈ cancels, ∃ reason, e = .cancel reason) ∧ (read t).layers = (read old).layers

theorem nextIs_cancels {p : Event → Bool} {cancels : Trace}
    (all : ∀ e ∈ cancels, ∃ reason, e = .cancel reason) (more : Trace) :
    nextIs p (cancels ++ more) = nextIs p more := by
  induction cancels with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨reason, rfl⟩ := all e (by simp)
    exact ih fun e m => all e (by simp [m])

theorem follow_cancels {cancels : Trace} (all : ∀ e ∈ cancels, ∃ reason, e = .cancel reason)
    (more : Trace) (now : Now) : follow isReported (cancels ++ more) now =
      follow isReported more (cancels.foldl Now.react now) := by
  induction cancels generalizing now with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨reason, rfl⟩ := all e (by simp)
    exact ih (fun e m => all e (by simp [m])) _

theorem IsDueStop.now {t : Trace} (h : IsDueStop t) : reportsStops t = true := by
  obtain ⟨old, cancels, rfl, reported, all, _⟩ := h
  refine reported _ (Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩)
  · have := nextIs_cancels (p := fun
      | .stopped .. | .raised _ .stopInCleanup .library => true
      | .raised _ .refused .library => (closedBy (read old).layers).isSome
      | _ => false) all []
    rw [List.append_nil] at this
    exact Bool.or_eq_true_iff.mpr (.inr (this.trans rfl))
  · have := follow_cancels all [] ((read old).react (.code Line.stops.label))
    rw [List.append_nil] at this
    exact this.trans rfl

theorem IsDueStop.cancel {t : Trace} (h : IsDueStop t) (reason : Err) :
    IsDueStop (t ++ [.cancel reason]) := by
  obtain ⟨old, cancels, rfl, reported, all, layers⟩ := h
  refine ⟨old, cancels ++ [.cancel reason], by simp, reported, ?_, by rw [read_snoc]; exact layers⟩
  intro e m
  rcases List.mem_append.mp m with m | m
  · exact all e m
  · exact ⟨reason, List.mem_singleton.mp m⟩

/-- The stop is reported, so nothing is due any more. -/
theorem IsDueStop.reported {t : Trace} (h : IsDueStop t) {e : Event}
    (is : (∃ s to, e = .stopped s to) ∨ (∃ no, e = .raised no .stopInCleanup .library) ∨
      ∃ no, e = .raised no .refused .library ∧ (closedBy (read t).layers).isSome = true) :
    AllReported (t ++ [e]) := by
  obtain ⟨old, cancels, rfl, reported, all, layers⟩ := h
  intro more next
  rw [List.append_assoc, List.append_assoc]
  refine reported _ (Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inr ?_), ?_⟩)
  · refine (nextIs_cancels all ([e] ++ more)).trans ?_
    rw [layers] at is
    rcases is with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl, closed⟩
    · rfl
    · rfl
    · exact closed
  · refine (follow_cancels all ([e] ++ more) _).trans (Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩)
    · rcases is with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> rfl
    · rw [read_snoc, read_append] at next
      exact next

/-! ## The rules -/

/-- Every announced stop has been reported, and the code that waits tells its stops. -/
def Honest (s : State) : Prop := AllReported s.trace ∧ StackTells s.stack

theorem Honest.emit {s : State} (h : Honest s) {e : Event}
    (other : e ≠ .code Line.stops.label := by simp) : Honest (s.emit [e]) := ⟨h.1.snoc other, h.2⟩

theorem honest_notice {s : State} (h : Honest s) (no : Nat) : Honest (s.notice no) := by
  unfold State.notice
  split
  · exact h
  · exact Honest.emit (s := { s with noticed := s.noticed ++ [no] }) h

theorem honest_note {s : State} (h : Honest s) (es : List (Nat × Err)) : Honest (s.note es) := by
  suffices ∀ s : State, Honest s → Honest (es.foldl (fun s e => s.notice e.1) s) from this s h
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun _ h => ih _ (honest_notice h _)

theorem honest_look {s : State} (h : Honest s) (o : Out) : Honest (s.look o) := by
  unfold State.look
  split <;> first | exact h | exact h.emit

theorem honest_report {s : State} (h : Honest s) (e : Err) (x : Exit) :
    Honest ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) :=
  honest_note (Honest.emit (s := { s with fresh := s.fresh + 1 }) h) _

theorem honest_endBlock {s : State} (h : Honest s) (o : Out) : Honest (s.endBlock o) := by
  unfold State.endBlock
  split
  · exact honest_report h _ _
  · exact honest_report (honest_note h _) _ _
  · exact honest_look h _

theorem honest_finish {s : State} (h : Honest s) (o : Out) (errors : List (Nat × Err)) :
    Honest (s.finish o errors) := by
  unfold State.finish
  split
  · dsimp only
    split
    · exact honest_look (honest_note h _) _
    · exact honest_endBlock (s := s.throw _ _) h.emit _
  · exact honest_endBlock h _

/-- The code of the mode tells its stops. -/
def Mode.tells : Mode → Prop
  | .ready p | .run p => Tells p
  | .wait _ (some (_, release)) => ∀ v, Tells (release v)
  | _ => True

/-- What holds after a rule that leaves no announced stop open. -/
def Speaks (s : State) : Prop := Honest s ∧ s.mode.tells

theorem speaks_look {s : State} (h : Honest s) (o : Out) : Speaks (s.look o) := by
  refine ⟨honest_look h o, ?_⟩
  unfold State.look
  split <;> trivial

theorem speaks_endBlock {s : State} (h : Honest s) (o : Out) : Speaks (s.endBlock o) := by
  refine ⟨honest_endBlock h o, ?_⟩
  unfold State.endBlock
  split
  · trivial
  · trivial
  · exact (speaks_look h _).2

theorem speaks_finish {s : State} (h : Honest s) (o : Out) (errors : List (Nat × Err)) :
    Speaks (s.finish o errors) := by
  refine ⟨honest_finish h o errors, ?_⟩
  unfold State.finish
  split
  · dsimp only
    split
    · exact (speaks_look (honest_note h _) _).2
    · exact (speaks_endBlock (s := s.throw _ _) h.emit _).2
  · exact (speaks_endBlock h _).2

theorem speaks_tidy {s : State} (h : Honest s) (id : Id) (kind : Kind) {owed : List Job}
    (tells : ∀ job ∈ owed, Tells job.run) (out : Out) (errors : List (Nat × Err)) :
    Speaks (s.tidy id kind owed out errors) := by
  unfold State.tidy
  cases owed with
  | nil => exact speaks_finish h.emit _ _
  | cons job rest =>
    have h : Honest (s.emit (job.resource.toList.map (.release · id))) := by
      cases job.resource with
      | none => exact ⟨by simpa [State.emit] using h.1, h.2⟩
      | some r => exact h.emit (e := .release r id)
    exact ⟨⟨h.1, h.2.cons (f := .cleaning id kind rest out errors) fun j m =>
      tells j (by simp [m])⟩, tells job (by simp)⟩

theorem speaks_enter {s : State} (h : Honest s) (kind : Kind) {frame : Id → Frame} {body : Prog}
    (top : (frame s.fresh).tells) (tells : Tells body) : Speaks (s.enter kind frame body) :=
  ⟨⟨h.1.snoc (e := .enter s.fresh kind) (by simp), h.2.cons top⟩, tells⟩

theorem speaks_recovered {s : State} (h : Honest s) (id : Id) (reason : Stop) (pick : Pick)
    {next : Stop → Prog} (tells : ∀ s, Tells (next s)) :
    Speaks (s.recovered id reason pick next) := by
  have h : Honest (s.emit [.closed id]) := h.emit
  unfold State.recovered
  dsimp only
  split
  · exact speaks_endBlock (s := (s.emit [.closed id]).throw _ _) h.emit _
  · exact ⟨honest_report h _ _, trivial⟩
  · exact speaks_look h _
  · exact speaks_enter h _ trivial (tells _)

theorem speaks_endFinally {s : State} (h : Honest s) (id : Id) (out : Out) (tail : Tail)
    (result : Out) : Speaks (s.endFinally id out tail result) := by
  have kept (o r : Out) (t : Tail) : StackTells (match o, r, t with
      | .leave x, .thrown .., _ | .leave x, .value _, .jumps => remember x s.stack
      | _, _, _ => s.stack) := by
    split <;> first | exact stackTells_remember h.2 _ | exact h.2
  unfold State.endFinally
  dsimp only
  split
  · exact ⟨h.emit (e := .left id .plain .finished), trivial⟩
  · exact ⟨⟨h.1.snoc (e := .left id .plain .jumped) (by simp), kept _ _ _⟩, trivial⟩
  · exact ⟨⟨h.1.snoc (e := .left id .plain .cut) (by simp), kept _ _ _⟩, trivial⟩

theorem speaks_pass {s : State} (h : Honest s) (o : Out) {f : Frame} (top : f.tells) :
    Speaks (s.pass o f) := by
  have caught (no : Nat) := honest_notice h no
  cases f with
  | guard id kind owed =>
    cases o with
    | thrown no e => exact speaks_tidy (caught no).emit _ _ top _ _
    | _ => exact speaks_tidy h.emit _ _ top _ _
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact speaks_tidy (caught no) _ _ top _ _
      | _ => exact speaks_tidy (honest_note h _) _ _ top _ _
    | _ => cases out <;> exact speaks_tidy h _ _ top _ _
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Speaks (if to = some id then _ else _ : State)
        split
        · exact speaks_recovered h _ _ _ top
        · exact ⟨h.emit (e := .left id .recovery .finished), trivial⟩
      | _ => exact ⟨h.emit (e := .left id .recovery .finished), trivial⟩
    | _ => exact ⟨h.emit (e := .left id .recovery .finished), trivial⟩
  | inFinally => exact speaks_endFinally h _ _ _ _
  | clause id =>
    cases o with
    | leave => exact ⟨h.emit (e := .answered id .closing), trivial⟩
    | _ => exact speaks_look h.emit _
  | next more => cases o <;> first | exact ⟨h, top _⟩ | exact ⟨h, trivial⟩
  | tryCatch other =>
    cases o with
    | thrown no e => exact ⟨h.emit (e := .caught no), top e⟩
    | _ => exact ⟨h, trivial⟩
  | closer => cases o <;> first | exact ⟨honest_note h _, trivial⟩ | exact ⟨h, trivial⟩
  | closedCallee => cases o <;> exact ⟨h, trivial⟩
  | tryFinally id cleanup tail =>
    exact ⟨⟨h.1.snoc (e := .clean id .plain (State.why o)) (by simp),
      h.2.cons (f := .inFinally id o tail) trivial⟩, top⟩
  | handle id => exact ⟨h.emit (e := .left id .handler .finished), trivial⟩
  | replacement id => exact ⟨h.emit (e := .left id .replacement .finished), trivial⟩
  | callee id => exact ⟨h.emit (e := .left id .generator .finished), trivial⟩

/-- A stop is reported, whether or not a line announced it. -/
theorem speaks_stop {s : State} (mid : Mid s .runs []) (tells : StackTells s.stack)
    (reason : Stop) (reports : ∀ e, ((∃ s to, e = .stopped s to) ∨
      (∃ no, e = .raised no .stopInCleanup .library) ∨ ∃ no, e = .raised no .refused .library ∧
        (closedBy (read s.trace).layers).isSome = true) → AllReported (s.trace ++ [e])) :
    Speaks (s.stop reason) := by
  unfold State.stop
  dsimp only
  split
  · rename_i x refused
    have closed := (closedBy_of_refused (by intro f; cases f <;> simp [Frame.isBlock]) mid.sound
      refused).1
    rw [← mid.at_.2, closedBy_plainly] at closed
    have raised : Honest ({ s with fresh := s.fresh + 1 }.emit
        [.raised s.fresh .refused .library]) :=
      ⟨reports _ (.inr (.inr ⟨s.fresh, rfl, by rw [closed]; rfl⟩)), tells⟩
    have noted := honest_note raised [(s.fresh, .refused)]
    exact ⟨noted, trivial⟩
  · exact ⟨⟨reports _ (.inl ⟨_, _, rfl⟩), tells⟩, trivial⟩
  · exact ⟨⟨reports _ (.inl ⟨_, _, rfl⟩), tells⟩, trivial⟩
  · exact ⟨⟨reports _ (.inr (.inl ⟨_, rfl⟩)), tells⟩, trivial⟩

theorem speaks_start {s : State} (h : Honest s) (breaks : Option Err)
    {opens : Option (Id × (Val → Prog))} {by_ : By} (tells : ∀ id, (Mode.wait id opens).tells) :
    Speaks (s.start breaks opens by_) := by
  unfold State.start
  split
  · exact ⟨honest_report h _ _, trivial⟩
  · exact speaks_look h _
  · exact ⟨h.emit (e := .raised s.fresh _ by_), trivial⟩
  · exact ⟨h.emit (e := .began ..), tells _⟩

theorem speaks_unanswered {s : State} (h : Honest s) : Speaks s.unanswered := by
  unfold State.unanswered
  split
  · exact speaks_start h _ fun _ => trivial
  · exact ⟨h.emit (e := .raised s.fresh _ .library), trivial⟩

theorem speaks_reserve {s : State} (h : Honest s) {next : Id → State}
    (goes : ∀ id, Speaks (next id)) : Speaks (s.reserve next) := by
  unfold State.reserve
  dsimp only
  split
  · exact ⟨honest_report h _ _, trivial⟩
  · exact goes _
  · exact speaks_unanswered h

/-- What `seek` finds is a frame of the stack. -/
theorem stands_of_found {want : Frame → Bool} {inside found : Bool} {hidden : Option Id} {k : Stack}
    {f : Frame} (h : seek want inside hidden k = .found f found) : f ∈ k := by
  induction k generalizing inside hidden with
  | nil => simp [seek] at h
  | cons g k ih =>
    unfold seek at h
    split at h <;> (try split at h) <;>
      first
        | exact List.mem_cons_of_mem _ (ih h)
        | (simp at h; done)
        | (simp only [Sought.found.injEq] at h; exact h.1 ▸ List.mem_cons_self)

/-- The line before a stop is the next thing that runs. -/
def Announces (s : State) : Prop :=
  s.mode = .run (.code Line.stops.label) ∧
    ∃ reason k, s.stack = .next (fun _ => .stop reason) :: k

/-- The line has run, and the stop is what the machine does next. -/
def Pending (s : State) : Prop :=
  (∃ v reason k, s.mode = .out (.value v) ∧ s.stack = .next (fun _ => .stop reason) :: k) ∨
    ∃ reason, s.mode = .run (.stop reason)

/-- The invariant of an announced run. -/
def Owns (s : State) : Prop :=
  Speaks s ∨ (Honest s ∧ Announces s) ∨ IsDueStop s.trace ∧ StackTells s.stack ∧ Pending s

theorem owns_begin {s : State} (h : Honest s) (mid : Mid s .runs []) (breaks : Option Err)
    {p : Prog} (tells : Tells p) : Owns (s.begin breaks p) := by
  cases tells with
  | line reason => exact .inr (.inl ⟨⟨h.1, h.2.cons fun _ => .stop reason⟩, rfl, _, _, rfl⟩)
  | code other => exact .inl ⟨h.emit (by simpa using other), trivial⟩
  | ret => exact .inl ⟨h, trivial⟩
  | raise e => exact .inl ⟨h.emit (e := .raised s.fresh e .code), trivial⟩
  | stop reason => exact .inl (speaks_stop mid h.2 reason fun e is => h.1.snoc (by
      rcases is with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> simp))
  | host => exact .inl (speaks_start h _ fun _ => trivial)
  | ask key v =>
    refine .inl ?_
    show Speaks (s.ask key v)
    unfold State.ask
    dsimp only
    split
    · exact ⟨honest_report h _ _, trivial⟩
    · rename_i id _ clause _ found
      have top : Frame.tells (.handle id _ clause) := h.2 _ (stands_of_found found)
      exact ⟨⟨h.1.snoc (e := .asked id) (by simp), h.2.cons (f := .clause id) trivial⟩, top v⟩
    · exact speaks_unanswered h
  | acquire release => exact .inl (speaks_reserve h fun _ => speaks_start h _ fun _ => release)
  | finalizer c =>
    exact .inl (speaks_reserve h fun scope => ⟨⟨h.1.snoc (e := .owned s.fresh scope) (by simp),
      stackTells_own h.2 _ c⟩, trivial⟩)
  | bind p k => exact .inl ⟨⟨h.1, h.2.cons k⟩, p⟩
  | call p => exact .inl (speaks_enter h _ trivial p)
  | handle c p => exact .inl (speaks_enter h _ c p)
  | recover p k => exact .inl (speaks_enter h _ k p)
  | tryCatch p k => exact .inl ⟨⟨h.1, h.2.cons k⟩, p⟩
  | tryFinally p c => exact .inl (speaks_enter h _ c p)
  | ensuring p c => exact .inl (speaks_enter h _ (by simpa [Frame.tells] using c) p)
  | «scoped» p => exact .inl (speaks_enter h _ (by simp [Frame.tells]) p)
  | forever p => exact .inl ⟨⟨h.1, h.2.cons fun _ => .forever p⟩, p⟩

theorem speaks_answer {s : State} (h : Honest s) (step : Id)
    {opens : Option (Id × (Val → Prog))} (mode : s.mode = .wait step opens)
    (tells : s.mode.tells) (reply : Reply) : Speaks (s.answer step opens reply) := by
  cases reply with
  | pending => exact ⟨h, tells⟩
  | ok v =>
    cases opens with
    | none => exact speaks_look h.emit _
    | some pair =>
      rw [mode] at tells
      exact speaks_look (s := State.emit { s.emit [.ended step (.ok v)] with
        stack := State.own pair.1 ⟨step, pair.2 v⟩ s.stack } [.owned step pair.1])
        ⟨(h.1.snoc (by simp)).snoc (by simp), stackTells_own h.2 _ (tells v)⟩ _
  | fail e =>
    have ended : Honest (s.emit [.ended step (.fail e)]) := h.emit
    unfold State.answer
    dsimp only
    split
    · split
      · exact speaks_look ended _
      · exact speaks_look (s := (s.emit [.ended step (.fail e)]).throw e .host) ended.emit _
    · exact ⟨ended.emit (e := .raised _ e .host), trivial⟩

theorem owns_hear {s : State} (h : Owns s) (cancel : Option Err) : Owns (s.hear cancel) := by
  unfold State.hear
  split
  · rename_i reason _
    rcases h with ⟨h, tells⟩ | ⟨h, announces⟩ | ⟨due, tells, pending⟩
    · exact .inl ⟨h.emit (e := .cancel reason), tells⟩
    · exact .inr (.inl ⟨h.emit (e := .cancel reason), announces⟩)
    · exact .inr (.inr ⟨due.cancel reason, tells, pending⟩)
  · exact h

theorem owns_step {s : State} (h : Owns s) (inStep : InStep s) (i : Input) : Owns (step i s) := by
  have heard := owns_hear h i.cancel
  have mode_ := (State.hear_same s i.cancel).1
  have stack_ := (State.hear_same s i.cancel).2.1
  have same (m : Mode) (mode : s.mode = m) : (s.hear i.cancel).mode = m := mode_.trans mode
  unfold step
  split
  · exact h
  · rename_i p mode
    have mode' := same _ mode
    have speaks : Speaks s := by
      rcases h with h | ⟨_, a, _⟩ | ⟨_, _, ⟨_, _, _, a, _⟩ | ⟨_, a⟩⟩
      · exact h
      all_goals simp [mode] at a
    have speaks' : Honest (s.hear i.cancel) := by
      rcases heard with h | ⟨h, _⟩ | ⟨_, _, ⟨_, _, _, a, _⟩ | ⟨_, a⟩⟩
      · exact h.1
      · exact h
      all_goals simp [mode'] at a
    split
    · exact .inl (speaks_look speaks' _)
    · have tells := speaks.2
      rw [mode] at tells
      exact .inl ⟨speaks.1.emit (e := .start), tells⟩
  · rename_i p mode
    have mode' := same _ mode
    have mid : Mid (s.hear i.cancel) .runs [] := by
      unfold InStep at inStep; rw [mode] at inStep; exact State.mid_hear inStep.1 _
    rcases heard with ⟨h, tells⟩ | ⟨h, a, _, _, stack⟩ | ⟨due, tells, ⟨_, _, _, a, _⟩ | ⟨r, a⟩⟩
    · rw [mode'] at tells
      exact owns_begin h mid _ tells
    · obtain rfl : p = .code Line.stops.label := by simpa [mode'] using a
      refine .inr (.inr ⟨⟨_, [], rfl, h.1, by simp, ?_⟩, h.2, .inl ⟨_, _, _, rfl, stack⟩⟩)
      show (read (_ ++ [_])).layers = _
      rw [read_snoc]
      exact congrArg Now.layers (State.run_eq mid.at_.1)
    · simp [mode'] at a
    · obtain rfl : p = .stop r := by simpa [mode'] using a
      exact .inl (speaks_stop mid tells r fun e is => due.reported is)
  · rename_i id opens mode
    have mode' := same _ mode
    rcases heard with ⟨h, tells⟩ | ⟨_, a, _⟩ | ⟨_, _, ⟨_, _, _, a, _⟩ | ⟨_, a⟩⟩
    · exact .inl (speaks_answer h id mode' tells _)
    all_goals simp [mode'] at a
  · rename_i o mode
    have mode' := same _ mode
    dsimp only
    rcases heard with ⟨h, _⟩ | ⟨_, a, _⟩ | ⟨due, tells, ⟨v, r, k, a, stack⟩ | ⟨_, a⟩⟩
    · split
      · exact .inl ⟨h.emit (e := .settled ..), trivial⟩
      · rename_i f k stack
        have below := h.2
        rw [stack] at below
        exact .inl (speaks_pass (s := { s.hear i.cancel with stack := k })
          ⟨h.1, fun g m => below g (by simp [m])⟩ o (below f (by simp)))
    · simp [mode'] at a
    · obtain rfl : o = .value v := by simpa [mode'] using a
      rw [stack] at tells ⊢
      exact .inr (.inr ⟨due, fun g m => tells g (List.mem_cons_of_mem _ m), .inr ⟨r, rfl⟩⟩)
    · simp [mode'] at a

/-- The last part of C4. No stop that an announced program makes is passed over in silence. -/
theorem reportsStops_always : AlwaysAnnounced reportsStops := by
  intro p world
  suffices ∀ (world : List Input) (s : State), Owns s → InStep s →
      Owns (world.foldl (fun s i => step i s) s) by
    have owns : Owns (run (announced p) world) := this world (start (announced p))
      (.inl ⟨⟨fun _ h => h, fun _ m => absurd m List.not_mem_nil⟩, tells_announced p⟩)
      (inStep_run _ [])
    rcases owns with ⟨h, _⟩ | ⟨h, _⟩ | ⟨due, _⟩
    · exact h.1.now
    · exact h.1.now
    · exact due.now
  intro world
  induction world with
  | nil => exact fun _ h _ => h
  | cons i world ih => exact fun s h inStep => ih _ (owns_step h inStep i) (inStep_step inStep i)

end Cringle.Tracked
