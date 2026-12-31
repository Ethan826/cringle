import EndsInOrder
import CleanupStages
/-! The proof of C1a: an exit closes the program from the inside out.

EndsInOrder.lean has the first three parts, which hold of every program. Blocks, cleanups and
clauses end innermost first, a settled run has ended them all, and the code after a block of the
library does not run where a program closes. CleanupStages.lean has the last two parts, which are
about programs that announce their cleanups. This file has the rules in which code runs or the host
answers, and puts the two invariants together over whole runs. -/
namespace Cringle.Tracked
namespace State

/-! ## The announced program runs, and the host answers -/

theorem follows_start {s : State} (h : Sure s) (breaks : Option Err)
    {opens : Option (Id × (Val → Prog))} {by_ : By} (lined : ∀ id, (Mode.wait id opens).lined) :
    Follows (s.start breaks opens by_) := by
  unfold start
  split
  · exact follows_report h _ _
  · exact follows_look h _
  · have thrown := sure_throw h (by assumption) by_
    exact follows_sure ⟨⟨thrown.fine, thrown.known, thrown.guarded⟩, thrown.free⟩ rfl
  · have began (shielded : Bool) :=
      h.toSteady.emit (e := .began s.fresh opens.isSome shielded)
        (linesRight_silent rfl _) (by simp)
    exact ⟨⟨Nat.lt_succ_self _, (began _).known⟩,
      .plain (began _).fine h.guarded h.free (lined _)⟩

theorem follows_unanswered {s : State} (h : Sure s) : Follows s.unanswered := by
  unfold unanswered
  split
  · exact follows_start h _ fun _ => trivial
  · exact follows_sure (sure_throw h _ _) rfl

theorem follows_reserve {s : State} (h : Sure s) {next : Id → State}
    (goes : ∀ id, Follows (next id)) : Follows (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact follows_report h _ _
  · exact goes _
  · exact follows_unanswered h

theorem follows_finalize {s : State} (h : Sure s) {p : Prog} (lined : Lined p) (scope : Id) :
    Follows (s.finalize (Line.cleanup.around p) scope) := by
  have owned := h.later.silent (.owned s.fresh scope)
  have line : lineOf (s.trace ++ [.owned s.fresh scope]) (some s.fresh) = .cleanup := by
    have known : Known (s.trace ++ [.owned s.fresh scope]) s.fresh s.stack :=
      h.known.snoc (Nat.le_refl _) (by simp)
    simp [lineOf, valueOf_new known (Nat.le_refl _)]
  refine follows_sure ⟨⟨owned.fine, owned.known.own scope ⟨⟨p, ?_, lined⟩, ?_⟩,
    h.guarded.own _ _⟩, (isCleaning_own _ _ _).trans h.free⟩ rfl
  · exact congrArg (Line.around · p) line.symm
  · intro r same
    cases same
    exact Nat.lt_succ_self _

theorem follows_begin {s : State} (h : Sure s) (breaks : Option Err) {p : Prog}
    (lined : Lined p) : Follows (s.begin breaks p) := by
  have push {f : Frame} {p : Prog} (top : f.lined s.trace s.fresh)
      (free : isCleaning (f :: s.stack) = false) (lined : Lined p) : Follows (s.push f p) :=
    follows_run ⟨⟨h.fine, h.known.cons top, h.guarded.push h.free _⟩, free⟩ rfl lined
  cases lined with
  | ret => exact follows_sure ⟨⟨h.fine, h.known, h.guarded⟩, h.free⟩ rfl
  | code label =>
    have said := h.silent (.code label)
    exact follows_sure ⟨⟨said.fine, said.known, said.guarded⟩, said.free⟩ rfl
  | raise e => exact follows_sure (sure_throw h _ _) rfl
  | stop reason =>
    show Follows (s.stop reason)
    unfold stop
    dsimp only
    have stopped (to : Option Id) := h.silent (.stopped reason to)
    split
    · exact follows_report h _ _
    · exact follows_sure ⟨⟨(stopped _).fine, (stopped _).known, h.guarded⟩, h.free⟩ rfl
    · exact follows_sure ⟨⟨(stopped _).fine, (stopped _).known, h.guarded⟩, h.free⟩ rfl
    · exact follows_sure (sure_throw h _ _) rfl
  | host => exact follows_start h _ fun _ => trivial
  | ask key v =>
    show Follows (s.ask key v)
    unfold ask
    dsimp only
    split
    · exact follows_report h _ _
    · rename_i id _ clause _ found
      have top : Frame.lined _ _ (.handle id _ clause) := h.known.lined _ (stands_of_found found)
      have asked := h.silent (.asked id)
      exact follows_run ⟨⟨asked.fine, asked.known.cons (f := .clause id) trivial,
        h.guarded.push h.free _⟩, rfl⟩ rfl (top v)
    · exact follows_unanswered h
  | acquire p lined =>
    exact follows_reserve h fun _ => follows_start h _ fun _ => ⟨p, fun _ => rfl, lined⟩
  | finalizer lined => exact follows_reserve h fun scope => follows_finalize h lined scope
  | bind p k => exact push k rfl p
  | call p => exact follows_enter h _ (by trivial) (fun _ => rfl) p
  | handle c p => exact follows_enter h _ c (fun _ => rfl) p
  | recover p k => exact follows_enter h _ k (fun _ => rfl) p
  | tryCatch p k => exact push k rfl p
  | tryFinally p c => exact follows_enter h _ ⟨_, rfl, c⟩ (fun _ => rfl) p
  | ensuring p c =>
    refine follows_enter h _ ?_ (fun _ => rfl) p
    intro job m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨⟨_, rfl, c⟩, by simp⟩
  | «scoped» p => exact follows_enter h _ (by simp [Frame.lined]) (fun _ => rfl) p
  | forever p => exact push (fun _ => .forever p) rfl p

/-- A step ends. An open gives the scope a release that says the value of the open. -/
theorem follows_answer {s : State} {step : Id} {opens : Option (Id × (Val → Prog))}
    (h : Follows s) (mode : s.mode = .wait step opens) (reply : Reply) :
    Follows (s.answer step opens reply) := by
  have h' := h
  obtain ⟨now, stage⟩ := h
  unfold KnownNow at now
  rw [mode] at now stage
  obtain ⟨below, known⟩ := now
  obtain ⟨fine, guarded, free, lined⟩ : Fine linesRight s.trace ∧ Guarded s.stack ∧
      isCleaning s.stack = false ∧ (Mode.wait step opens).lined := by
    cases stage with
    | plain a b c d => exact ⟨a, b, c, d⟩
  have ended (reply : Reply) : Sure (s.emit [.ended step reply]) := by
    refine ⟨⟨fine.snoc (linesRight_silent rfl _), known.snoc (Nat.le_of_lt below) ?_, guarded⟩,
      free⟩
    intro _ _ same
    cases same
    exact ⟨Nat.le_refl _, below⟩
  cases reply with
  | pending => exact h'
  | ok v =>
    cases opens with
    | none => exact follows_look (ended _) _
    | some pair =>
      obtain ⟨scope, release⟩ := pair
      obtain ⟨p, same, lined⟩ := lined
      have owned := (ended (.ok v)).silent (.owned step scope)
      refine follows_look (s := { State.emit (s.emit [.ended step (.ok v)]) [.owned step scope]
        with stack := own scope ⟨step, release v⟩ s.stack })
        ⟨⟨owned.fine, owned.known.own scope ⟨⟨p v, ?_, lined v⟩, ?_⟩, guarded.own _ _⟩,
          (isCleaning_own _ _ _).trans free⟩ _
      · have value : valueOf ((s.trace ++ [.ended step (.ok v)]) ++ [.owned step scope]) step =
            some v := by
          have none := valueOf_new known (Nat.le_refl _)
          unfold valueOf at none ⊢
          simp [List.findSome?_append, none]
        have line : lineOf ((s.trace ++ [.ended step (.ok v)]) ++ [.owned step scope])
            (some step) = .release v := by simp only [lineOf, value]; rfl
        exact (same v).trans (congrArg (Line.around · (p v)) line.symm)
      · intro r same
        cases same
        exact below
  | fail e =>
    unfold answer
    dsimp only
    split
    · split
      · exact follows_look (ended _) _
      · exact follows_look (sure_throw (ended _) _ _) _
    · exact follows_sure (sure_throw (ended _) _ _) rfl

theorem follows_hear {s : State} (h : Follows s) (cancel : Option Err) :
    Follows (s.hear cancel) := by
  unfold hear
  split
  · rename_i reason _
    obtain ⟨known, stage⟩ := h
    have fine {t : Trace} (h : Fine linesRight t) : Fine linesRight (t ++ [.cancel reason]) :=
      h.snoc (linesRight_silent rfl _)
    refine ⟨?_, ?_⟩
    · unfold KnownNow at known ⊢
      dsimp only [emit]
      split <;> rename_i mode <;> simp only [mode] at known
      · exact ⟨known.1, known.2.snoc (Nat.le_refl _) (by simp)⟩
      · exact known.snoc (Nat.le_refl _) (by simp)
    · show Stage (s.trace ++ [.cancel reason]) s.mode s.stack
      revert stage
      generalize s.mode = m
      generalize s.stack = k
      intro stage
      cases stage with
      | plain a b c d => exact .plain (fine a) b c d
      | leaves a b c => exact .leaves (fine a) b c
      | due a b c => exact .due (a.cancel _) b c
      | first a b c => exact .first (a.cancel _) b c
      | begun a b c => exact .begun (fine a) b c
      | runs a b c => exact .runs (fine a) b c
      | ends a b => exact .ends (fine a) b
      | last a b => exact .last (fine a) b
      | said a b c => exact .said (fine a) b (isOver_cancel c _)
      | returns a b c => exact .returns (fine a) b (isOver_cancel c _)
      | over a b c => exact .over (fine a) b (isOver_cancel c _)
  · exact h

/-! ## One step -/

/-- Code runs. In the stages of a cleanup, the machine only goes on to the next stage. -/
theorem follows_code {s : State} {p : Prog} (h : Follows s) (mode : s.mode = .run p)
    (breaks : Option Err) : Follows (s.begin breaks p) := by
  obtain ⟨known, stage⟩ := h
  unfold KnownNow at known
  rw [mode] at known stage
  have silent (label : Nat) : Known (s.trace ++ [.code label]) s.fresh s.stack :=
    known.snoc (Nat.le_refl _) (by simp)
  generalize stack : s.stack = k at stage
  have known' : Known s.trace s.fresh k := stack ▸ known
  cases stage with
  | plain a b c d => exact follows_begin ⟨⟨a, known, stack ▸ b⟩, stack ▸ c⟩ _ d
  | due a b c =>
    refine ⟨known.cons (f := .next _) fun v => .bind c fun v => .bind (.code _) fun _ => .ret v, ?_⟩
    exact .first a (stack ▸ b) c
  | first a b c =>
    refine ⟨silent _, ?_⟩
    show Stage _ _ s.stack
    rw [stack]
    exact .begun a.said b c
  | runs a b c =>
    refine ⟨known.cons (f := .next _) fun v => .bind (.code _) fun _ => .ret v, ?_⟩
    exact .plain a ⟨stack ▸ b, fun _ => .inl rfl⟩ rfl c
  | ends a b =>
    exact ⟨known.cons (f := .next _) fun _ => .ret _, .last a (stack ▸ b)⟩
  | last a b =>
    refine ⟨silent _, ?_⟩
    show Stage _ _ s.stack
    rw [stack]
    have over : isOver (s.trace ++ [.code Line.over.label]) = true := by simp [isOver, nextIs]
    exact .said (a.snoc (linesRight_silent rfl _)) b over
  | returns a b c =>
    refine ⟨known, ?_⟩
    show Stage _ _ s.stack
    rw [stack]
    exact .over a b c

/-- What `step` does with an outcome. -/
def goesOn (s : State) (o : Out) : Stack → State
  | [] => s.settle o
  | f :: k => { s with stack := k }.pass o f

/-- An outcome goes through one frame, or it ends the run. -/
theorem follows_outcome {s : State} {o : Out} (h : Follows s) (inStep : InStep s)
    (mode : s.mode = .out o) : Follows (s.goesOn o s.stack) := by
  obtain ⟨known, stage⟩ := h
  unfold KnownNow at known
  rw [mode] at known stage
  generalize stack : s.stack = k at stage known
  have pass (fine : Fine linesRight s.trace) (guarded : Guarded k)
      (over : ∀ v, o = .value v → isCleaning k = true → isOver s.trace = true) :
      Follows (s.goesOn o k) := by
    cases k with
    | nil =>
      have settled (primary : Primary) (errors : List (Nat × Err)) :
          Follows ({ s with mode := .settled }.emit [.settled primary errors]) := by
        refine ⟨?_, ?_⟩
        · show Known _ _ s.stack
          exact stack ▸ known.snoc (Nat.le_refl _) (by simp)
        · show Stage _ _ s.stack
          rw [stack]
          exact .plain (fine.snoc (linesRight_silent rfl _)) guarded rfl trivial
      exact settled _ _
    | cons f k => exact follows_pass inStep fine known guarded mode stack over
  cases stage with
  | plain a b c d => exact pass a b fun _ _ cleaning => by simp [c] at cleaning
  | leaves a b c => exact pass a b fun v same => absurd same (c v)
  | over a b c => exact pass a b fun _ _ _ => c
  | begun a b c => exact ⟨known.tail, .runs a b c⟩
  | said a b c => exact ⟨known.tail, .returns a b c⟩

end State

theorem follows_step {s : State} (h : Follows s) (inStep : InStep s) (i : Input) :
    Follows (step i s) := by
  have heard := State.follows_hear h i.cancel
  have good := fun ready => State.inStep_hear inStep ready i.cancel
  obtain ⟨mode, _, _⟩ := State.hear_same s i.cancel
  unfold step
  split
  · exact h
  · rename_i p ready
    rw [ready] at mode
    obtain ⟨known, stage⟩ := heard
    unfold KnownNow at known
    rw [mode] at known stage
    cases stage with
    | plain a b c d =>
      have sure : Sure (s.hear i.cancel) := ⟨⟨a, known, b⟩, c⟩
      split
      · exact State.follows_look sure _
      · have h : Sure s := by
          obtain ⟨known, stage⟩ := h
          unfold KnownNow at known
          rw [ready] at known stage
          cases stage with
          | plain a b c d => exact ⟨⟨a, known, b⟩, c⟩
        have started := h.silent .start
        exact State.follows_run ⟨⟨started.fine, started.known, started.guarded⟩, started.free⟩
          rfl d
  · rename_i p run
    exact State.follows_code heard (mode.trans run) _
  · rename_i id opens wait
    exact State.follows_answer heard (mode.trans wait) _
  · rename_i o out
    exact State.follows_outcome heard (good (by simp [out])) (mode.trans out)

/-! ## Every run -/

/-- A step keeps the first three parts. A run that has settled does nothing more. -/
def Orders (s : State) : Prop :=
  Owes closesRight s.trace fun more => s.mode = .settled → more = []

theorem inOrder_step {s : State} (h : Orders s) (inStep : InStep s) (keeps : KeepsCaught s)
    (i : Input) : Orders (step i s) := by
  by_cases settled : s.mode = .settled
  · have : step i s = s := by simp [step, settled]
    rw [this]
    exact h
  have h : State.Orderly s := h.weaken fun _ _ same => absurd same settled
  have heard := State.orderly_hear h i.cancel
  have good := fun ready => State.inStep_hear inStep ready i.cancel
  obtain ⟨mode, _, _⟩ := State.hear_same s i.cancel
  unfold step
  split
  · contradiction
  · rename_i p ready
    have heardMid : Mid (s.hear i.cancel) .runs [] := by
      simp only [InStep, ready] at inStep
      exact State.mid_hear inStep.2.2 _
    split
    · exact Fine.owes (State.orderly_look heard (fun free => by rw [heardMid.canLook, free]) _
        (.inl fun _ => trivial)) _
    · exact Fine.owes (State.orderly_apart h .start) _
  · rename_i p run
    have good := good (by simp [run])
    rw [run] at mode
    simp only [InStep, mode] at good
    exact Fine.owes (State.orderly_begin heard good.1 _ _) _
  · rename_i id opens wait
    have good := good (by simp [wait])
    rw [wait] at mode
    simp only [InStep, mode] at good
    exact Fine.owes (State.orderly_answer heard good.1 _ _) _
  · rename_i o out
    have good := good (by simp [out])
    rw [out] at mode
    dsimp only
    split
    · rename_i empty
      have ended := (State.inStep_settle good mode empty).1
      refine Owes.snoc heard (fun _ _ => trivial) fun more last => ?_
      obtain rfl := last rfl
      have layers : (read (s.hear i.cancel).trace).reachEnd.layers = [] := by
        have : (read ((s.hear i.cancel).trace ++ [.settled _ _])).layers = [] := ended
        rw [read_snoc] at this
        exact this
      simp [closesRight, isInnermost, isEnding, Now.before, layers]
    · exact Fine.owes (State.orderly_pass good (keepsCaught_hear keeps _) heard mode
        (by assumption)) _

/-- The first three parts of C1a. -/
theorem closesRight_run (p : Prog) (world : List Input) : Orders (run p world) := by
  have from_ : ∀ s, Orders s → InStep s → KeepsCaught s →
      Orders (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h _ _ => h
    | cons i rest ih =>
      exact fun _ h inStep keeps =>
        ih _ (inOrder_step h inStep keeps i) (inStep_step inStep i) (keepsCaught_step keeps i)
  exact from_ _ .nil (inStep_run p []) (keepsCaught_run p [])

/-- The last two parts of C1a, as an invariant of announced programs. -/
theorem follows_run_announced (p : Prog) (world : List Input) :
    Follows (run (announced p) world) := by
  have from_ : ∀ s, Follows s → InStep s → Follows (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h _ => h
    | cons i rest ih =>
      exact fun _ h inStep => ih _ (follows_step h inStep i) (inStep_step inStep i)
  exact from_ _ ⟨⟨by simp [start], by simp [start]⟩, .plain .nil trivial rfl (lined_announced p)⟩
    (inStep_run _ [])

theorem Stage.now {t : Trace} {m : Mode} {k : Stack} (h : Stage t m k) :
    ∀ past e future, t = past ++ e :: future → linesRight past e future = true := by
  cases h with
  | due a | first a => exact a.now rfl
  | plain a | leaves a | begun a | runs a | ends a | last a | said a | returns a | over a =>
    exact a.now trivial

/-- C1a. In every run the program closes from the inside out, each block once, and a settled run
has closed it all. In a program that announces its cleanups, each cleanup starts with its first
line, and one that is over without an error or an exit has run its last line. -/
theorem insideOut_always : C1a := by
  have order (p : Prog) (world : List Input) :=
    (closesRight_iff _).mp ((closesRight_run p world).now fun _ => rfl)
  have lines (p : Prog) (world : List Input) :=
    (linesRight_iff _).mp (follows_run_announced p world).2.now
  exact ⟨fun p world => (order p world).1, fun p world => (order p world).2.1,
    fun p world => (order p world).2.2, fun p world => (lines p world).1,
    fun p world => (lines p world).2⟩

end Cringle.Tracked
