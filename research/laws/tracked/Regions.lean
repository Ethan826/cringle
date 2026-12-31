import AfterCancel
import FiniteEnds
/-! Which code a `Stoppable` program can still run, in every state of its run.

A stack has regions. The code of the program itself may loop. A job of a cleanup and a clause are
finite, and so is all code above them. A frame `cleaning` or `clause` is where such a region
starts. A plain `finally` can only be inside one, and so can the frames that say who closes the
rest after JavaScript replaced a close. So the program itself is never under a close that was
replaced, and the runner looks for a cancellation there (`free_of_program`).

`steady_step` says that each step keeps this. Nothing here needs a cancellation. -/
namespace Cringle.Tracked.Canceled

inductive Region
  /-- The program itself. -/
  | program
  /-- Inside a cleanup or a clause. -/
  | inside

/-- The code that may run in this region. -/
def Region.Allows : Region → Prog → Prop
  | .program => Stoppable
  | .inside => Finite

def FiniteJobs (owed : List Job) : Prop := ∀ job ∈ owed, Finite job.run

/-- A frame that may be in this region, with the code that it holds. -/
def Region.Holds (r : Region) : Frame → Prop
  | .next next => ∀ v, r.Allows (next v)
  | .handle _ _ clause => ∀ v, Finite (clause v)
  | .recover _ _ next => ∀ s, r.Allows (next s)
  | .tryCatch next => ∀ e, r.Allows (next e)
  | .callee _ | .replacement _ => True
  | .guard _ _ owed => FiniteJobs owed
  | .tryFinally _ cleanup _ => r = .inside ∧ Finite cleanup
  | .inFinally .. | .closer _ | .closedCallee _ => r = .inside
  | .clause _ | .cleaning .. => False

/-- A frame with a cleanup or a clause above it. -/
def Starts : Frame → Prop
  | .clause _ => True
  | .cleaning _ _ owed _ _ => FiniteJobs owed
  | _ => False

/-- A stack whose top is in this region. -/
inductive Built : Region → Stack → Prop
  | nil : Built .program []
  | frame {r : Region} {f : Frame} {k : Stack} : r.Holds f → Built r k → Built r (f :: k)
  | inside {r : Region} {f : Frame} {k : Stack} : Starts f → Built r k → Built .inside (f :: k)

/-- The code that runs next is allowed in this region. -/
def Region.Runs (r : Region) (k : Stack) : Mode → Prop
  | .ready p => Stoppable p ∧ k = []
  | .run p => r.Allows p
  | .wait _ (some (_, release)) => ∀ v, Finite (release v)
  | _ => True

/-- **The invariant.** All code that the state can still run is allowed where it would run. -/
def Steady (s : State) : Prop := ∃ r, Built r s.stack ∧ r.Runs s.stack s.mode

/-! ## What a program is made of -/

/-- The parts of a program that may run in this region. -/
def Region.Parts (r : Region) : Prog → Prop
  | .acquire release => ∀ v, Finite (release v)
  | .finalizer cleanup => Finite cleanup
  | .bind p k => r.Allows p ∧ ∀ v, r.Allows (k v)
  | .call p | .scoped p | .forever p => r.Allows p
  | .handle _ clause p => (∀ v, Finite (clause v)) ∧ r.Allows p
  | .recover _ p k => r.Allows p ∧ ∀ s, r.Allows (k s)
  | .tryCatch p k => r.Allows p ∧ ∀ e, r.Allows (k e)
  | .tryFinally p cleanup _ => r = .inside ∧ r.Allows p ∧ Finite cleanup
  | .ensuring p cleanup => r.Allows p ∧ Finite cleanup
  | _ => True

theorem parts {r : Region} {p : Prog} (h : r.Allows p) : r.Parts p := by
  cases r <;> cases h <;> first
    | trivial
    | assumption
    | exact ⟨by assumption, by assumption⟩
    | exact ⟨rfl, by assumption, by assumption⟩

/-! ## The program itself -/

/-- No cleanup and no close is under the code of the program itself. -/
theorem free_of_program {k : Stack} (h : Built .program k) : isFree k = true := by
  generalize region : Region.program = r at h
  induction h with
  | nil => rfl
  | @frame r f k holds _ ih =>
    subst region
    have rest := ih rfl
    unfold isFree at rest ⊢
    cases f <;> first | exact rest | exact holds.elim | cases holds
  | inside => cases region

/-- A stack in the program itself does not become one inside a cleanup or a clause. -/
theorem later_program {E : Relation} {k k' : Stack} (later : Later E k k') :
    Built .program k → ∀ {r : Region}, Built r k' → r = .program := by
  induction later with
  | nil => intro _ r h; cases h; rfl
  | @frame f f' _ _ first _ ih =>
    intro before r after
    cases before with
    | frame holds below =>
      cases after with
      | frame _ below' => exact ih below below'
      | inside starts _ =>
        cases first with
        | same => cases f <;> first | exact starts.elim | exact holds.elim
        | owes => exact starts.elim
  | closer x _ ih | closedCallee x _ ih =>
    intro before r after
    cases after with
    | frame holds below => cases holds; exact ih before below
    | inside starts _ => exact starts.elim

/-- Every clause on the stack ends, below the ones after it. -/
theorem endClauses {r : Region} {k : Stack} (h : Built r k) :
    ∀ hidden, EndClauses (canAsk hidden k) := by
  induction h with
  | nil => exact fun hidden => by cases hidden <;> trivial
  | @frame r f k holds _ ih =>
    intro hidden
    cases f with
    | handle id key clause =>
      cases hidden with
      | none => exact ⟨fun v => endsBelow (holds v) _ (ih none), ih none⟩
      | some _ => exact ih _
    | _ => cases hidden <;> exact ih _
  | @inside r f k starts _ ih =>
    intro hidden
    cases f <;> first | exact starts.elim | (cases hidden <;> exact ih _)

/-! ## Changes of the stack -/

theorem Built.handler {r : Region} {k : Stack} (h : Built r k) {id : Id} {key : Nat}
    {clause : Val → Prog} (m : .handle id key clause ∈ k) : ∀ v, Finite (clause v) := by
  induction h with
  | nil => cases m
  | frame holds _ ih =>
    cases m with
    | head => exact holds
    | tail _ m => exact ih m
  | inside starts _ ih =>
    cases m with
    | head => exact starts.elim
    | tail _ m => exact ih m

theorem built_own {r : Region} {k : Stack} (h : Built r k) (scope : Id) {job : Job}
    (finite : Finite job.run) : Built r (State.own scope job k) := by
  induction h with
  | nil => exact .nil
  | @frame r f k holds _ ih =>
    refine .frame ?_ ih
    cases f with
    | guard id kind owed =>
      cases kind with
      | «scope» =>
        show FiniteJobs (if id = scope then job :: owed else owed)
        split
        · intro j m
          rcases List.mem_cons.mp m with rfl | m
          · exact finite
          · exact holds j m
        · exact holds
      | _ => exact holds
    | _ => exact holds
  | @inside r f k starts _ ih =>
    refine .inside ?_ ih
    cases f <;> first | exact starts | exact starts.elim

/-- If JavaScript replaces a close inside a cleanup or a clause, the marks that this leaves on the
stack stay inside it, and do not reach the program itself. -/
theorem built_remember {k : Stack} (h : Built .inside k) (x : Exit) :
    Built .inside (remember x k) := by
  generalize region : Region.inside = r at h
  induction h with
  | nil => cases region
  | @frame r f k holds below ih =>
    subst region
    have rest := ih rfl
    unfold remember
    split
    · exact .frame holds (.frame (f := .closedCallee x) rfl rest)
    · exact .frame holds below
    all_goals first
      | exact .frame (f := .closer x) rfl (.frame holds below)
      | exact .frame holds rest
  | @inside r f k starts below _ =>
    cases f <;> first
      | exact starts.elim
      | exact .frame (f := .closer x) rfl (.inside starts below)

/-! ## The rules -/

/-- A rule that leaves the stack alone, and an outcome is on its way. -/
theorem steady_out {r : Region} {s s' : State} (h : Built r s.stack) (same : SameStack s s')
    (isOut : IsOut s') : Steady s' := by
  obtain ⟨o, mode⟩ := isOut
  exact ⟨r, by rw [same.stack]; exact h, by rw [mode]; trivial⟩

theorem steady_tidy {r : Region} {s : State} (h : Built r s.stack) (id : Id) (kind : Kind)
    {owed : List Job} (finite : FiniteJobs owed) (out : Out) (errors : List (Nat × Err)) :
    Steady (s.tidy id kind owed out errors) := by
  cases owed with
  | nil =>
    exact steady_out (s := s.emit [.left id kind .finished]) h (State.same_finish _ _ _)
      (State.isOut_finish _ _ _)
  | cons job rest =>
    exact ⟨.inside, .inside (f := .cleaning id kind rest out errors)
      (fun j m => finite j (List.mem_cons_of_mem _ m)) h, finite job (List.mem_cons_self ..)⟩

theorem steady_endFinally {s : State} (h : Built .inside s.stack) (id : Id) (out : Out)
    (tail : Tail) (result : Out) : Steady (s.endFinally id out tail result) := by
  refine ⟨.inside, ?_, ?_⟩
  · unfold State.endFinally
    cases result <;> cases tail <;> cases out <;>
      first | exact h | exact built_remember h _
  · obtain ⟨o, mode⟩ := State.isOut_endFinally s id out tail result
    rw [mode]; trivial

theorem steady_recovered {r : Region} {s : State} (h : Built r s.stack) (id : Id) (reason : Stop)
    (pick : Pick) {next : Stop → Prog} (allowed : ∀ s, r.Allows (next s)) :
    Steady (s.recovered id reason pick next) := by
  unfold State.recovered
  dsimp only
  split
  · exact steady_out (s := s.emit [.closed id]) h
      ((State.same_throw _ _ _).trans (State.same_endBlock _ _)) (State.isOut_endBlock _ _)
  · exact steady_out (s := s.emit [.closed id]) h (State.same_report _ _ _) ⟨_, rfl⟩
  · exact steady_out (s := s.emit [.closed id]) h (State.same_look _ _) (State.isOut_look _ _)
  · exact ⟨r, .frame (f := .replacement s.fresh) trivial h, allowed _⟩

/-- An outcome goes through a frame that starts a region, and gets out of that. -/
theorem steady_starts {r : Region} {s : State} (h : Built r s.stack) (o : Out) {f : Frame}
    (starts : Starts f) : Steady (s.pass o f) := by
  cases f with
  | clause id =>
    cases o with
    | leave => exact ⟨r, h, trivial⟩
    | _ => exact steady_out (s := s.emit _) h (State.same_look _ _) (State.isOut_look _ _)
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v =>
        exact steady_tidy (by rw [(State.same_notice s no).stack]; exact h) _ _ starts _ _
      | _ => exact steady_tidy (by rw [(State.same_note s _).stack]; exact h) _ _ starts _ _
    | _ => cases out <;> exact steady_tidy h _ _ starts _ _
  | _ => exact starts.elim

/-- An outcome goes through any other frame, and stays in its region. -/
theorem steady_holds {r : Region} {s : State} (h : Built r s.stack) (o : Out) {f : Frame}
    (holds : r.Holds f) : Steady (s.pass o f) := by
  cases f with
  | guard id kind owed =>
    cases o with
    | thrown no e =>
      exact steady_tidy (s := (s.notice no).emit _)
        (by show Built r (s.notice no).stack; rw [(State.same_notice s no).stack]; exact h)
        _ _ holds _ _
    | _ => exact steady_tidy (s := s.emit _) h _ _ holds _ _
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Steady (if to = some id then _ else _ : State)
        split
        · exact steady_recovered h _ _ _ holds
        · exact ⟨r, h, trivial⟩
      | _ => exact ⟨r, h, trivial⟩
    | _ => exact ⟨r, h, trivial⟩
  | inFinally id out tail =>
    cases holds
    have rule : s.pass o (.inFinally id out tail) = s.endFinally id out tail o := by
      cases o <;> rfl
    rw [rule]
    exact steady_endFinally h _ _ _ _
  | next | tryCatch => cases o <;> first | exact ⟨r, h, holds _⟩ | exact ⟨r, h, trivial⟩
  | closer x =>
    cases o with
    | thrown no e =>
      refine ⟨r, ?_, trivial⟩
      show Built r (s.note _).stack
      rw [(State.same_note s _).stack]
      exact h
    | _ => exact ⟨r, h, trivial⟩
  | tryFinally id cleanup tail =>
    obtain ⟨rfl, finite⟩ := holds
    exact ⟨.inside, .frame (f := .inFinally id o tail) rfl h, finite⟩
  | clause | cleaning => exact holds.elim
  | _ => cases o <;> exact ⟨r, h, trivial⟩

theorem steady_start {r : Region} {s : State} (h : Built r s.stack) (breaks : Option Err)
    {opens : Option (Id × (Val → Prog))} {by_ : By}
    (finite : ∀ step, r.Runs s.stack (.wait step opens)) :
    Steady (s.start breaks opens by_) := by
  unfold State.start
  split
  · exact steady_out h (State.same_report s _ _) ⟨_, rfl⟩
  · exact steady_out h (State.same_look s _) (State.isOut_look _ _)
  · exact ⟨r, h, trivial⟩
  · exact ⟨r, h, finite _⟩

theorem steady_unanswered {r : Region} {s : State} (h : Built r s.stack) : Steady s.unanswered := by
  unfold State.unanswered
  split
  · exact steady_start h _ fun _ => trivial
  · exact ⟨r, h, trivial⟩

theorem steady_reserve {r : Region} {s : State} (h : Built r s.stack) {next : Id → State}
    (goes : ∀ id, Steady (next id)) : Steady (s.reserve next) := by
  unfold State.reserve
  dsimp only
  split
  · exact steady_out h (State.same_report s _ _) ⟨_, rfl⟩
  · exact goes _
  · exact steady_unanswered h

theorem steady_begin {r : Region} {s : State} (h : Built r s.stack) (breaks : Option Err)
    {p : Prog} (allowed : r.Allows p) : Steady (s.begin breaks p) := by
  have code := parts allowed
  cases p with
  | ret | code | raise => exact ⟨r, h, trivial⟩
  | stop reason => exact steady_out h (State.same_stop s reason) (State.isOut_stop s reason)
  | host => exact steady_start h _ fun _ => trivial
  | ask key v =>
    show Steady (s.ask key v)
    unfold State.ask
    dsimp only
    split
    · exact steady_out h (State.same_report s _ _) ⟨_, rfl⟩
    · rename_i id _ clause _ found
      obtain ⟨_, above, below, _, stack, _⟩ := seek_finds found
      have finite := h.handler (stack ▸ List.mem_append_right above (List.mem_cons_self ..))
      exact ⟨.inside, .inside (f := .clause id) trivial h, finite v⟩
    · exact steady_unanswered h
  | acquire release => exact steady_reserve h fun _ => steady_start h _ fun _ => code
  | finalizer c => exact steady_reserve h fun scope => ⟨r, built_own h _ code, trivial⟩
  | bind p k => exact ⟨r, .frame (f := .next k) code.2 h, code.1⟩
  | call p => exact ⟨r, .frame (f := .callee s.fresh) trivial h, code⟩
  | handle key c p => exact ⟨r, .frame (f := .handle s.fresh key c) code.1 h, code.2⟩
  | recover selects p k => exact ⟨r, .frame (f := .recover s.fresh selects k) code.2 h, code.1⟩
  | tryCatch p k => exact ⟨r, .frame (f := .tryCatch k) code.2 h, code.1⟩
  | tryFinally p c tail =>
    exact ⟨r, .frame (f := .tryFinally s.fresh c tail) ⟨code.1, code.2.2⟩ h, code.2.1⟩
  | ensuring p c =>
    refine ⟨r, .frame (f := .guard s.fresh .ensuring [⟨none, c⟩]) (fun job m => ?_) h, code.1⟩
    obtain rfl := List.mem_singleton.mp m
    exact code.2
  | «scoped» p =>
    exact ⟨r, .frame (f := .guard s.fresh .scope []) (fun _ m => absurd m List.not_mem_nil) h,
      code⟩
  | forever p => exact ⟨r, .frame (f := .next fun _ => .forever p) (fun _ => allowed) h, code⟩

/-- The host answers. An open hands over a finite release. -/
theorem steady_answer {r : Region} {s : State} (h : Built r s.stack) {step : Id}
    {opens : Option (Id × (Val → Prog))} (mode : s.mode = .wait step opens)
    (finite : r.Runs s.stack s.mode) (reply : Reply) : Steady (s.answer step opens reply) := by
  cases reply with
  | pending => exact ⟨r, h, finite⟩
  | ok v =>
    cases opens with
    | none => exact steady_out (s := s.emit _) h (State.same_look _ _) (State.isOut_look _ _)
    | some pair =>
      rw [mode] at finite
      exact steady_out (s := State.emit { s.emit [.ended step (.ok v)] with
        stack := State.own pair.1 ⟨step, pair.2 v⟩ s.stack } [.owned step pair.1])
        (built_own h _ (finite v)) (State.same_look _ _) (State.isOut_look _ _)
  | fail e =>
    unfold State.answer
    dsimp only
    split
    · split
      · exact steady_out (s := s.emit _) h (State.same_look _ _) (State.isOut_look _ _)
      · exact steady_out (s := (s.emit [.ended step (.fail e)]).throw e .host) h
          (State.same_look _ _) (State.isOut_look _ _)
    · exact ⟨r, h, trivial⟩

/-- **Each step keeps the invariant.** -/
theorem steady_step (i : Input) {s : State} (h : Steady s) : Steady (step i s) := by
  obtain ⟨r, built, runs⟩ := h
  have built' : Built r (s.hear i.cancel).stack := by rw [State.stack_hear]; exact built
  unfold step
  split
  · exact ⟨r, built, runs⟩
  · rename_i mode
    rw [mode] at runs
    split
    · exact steady_out built' (State.same_look _ _) (State.isOut_look _ _)
    · rw [runs.2]
      exact ⟨.program, .nil, runs.1⟩
  · rename_i mode
    rw [mode] at runs
    exact steady_begin built' _ runs
  · rename_i mode
    refine steady_answer built' ((State.mode_hear _ _).trans mode) ?_ _
    rw [State.mode_hear, State.stack_hear]; exact runs
  · dsimp only
    split
    · exact ⟨r, built', trivial⟩
    · rename_i stack
      rw [stack] at built'
      cases built' with
      | frame holds below => exact steady_holds below _ holds
      | inside starts below => exact steady_starts below _ starts

theorem steady_run {p : Prog} (stoppable : Stoppable p) (world : List Input) :
    Steady (run p world) := by
  have from_ : ∀ s : State, Steady s → Steady (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h => h
    | cons i world ih => exact fun s h => ih _ (steady_step i h)
  exact from_ _ ⟨.program, .nil, stoppable, rfl⟩

end Cringle.Tracked.Canceled
