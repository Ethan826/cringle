import ReaderMatches
/-! What it means that the runner has seen a cancellation.

The machine keeps no such mark. Once the reader has it, an exit that goes to the end of the run is
on its way or waits in a frame, until the run has settled. So no recovery can take it. -/
namespace Cringle.Tracked

/-- A frame holds an exit that goes to the end of the run. -/
def Dooms (k : Stack) : Prop := ∃ x ∈ exitsIn k, x.target = none

/-- An exit to the end of the run is on its way or in a frame, or the run has settled. -/
def Doomed (s : State) : Prop :=
  s.mode = .settled ∨ (∃ x, s.mode = .out (.leave x) ∧ x.target = none) ∨ Dooms s.stack

/-! ## The reader -/

theorem reachEnd_seen (now : Now) : now.reachEnd.seen = now.seen := by
  unfold Now.reachEnd
  dsimp only
  split <;> (try split) <;> (try simp only [Bool.false_or]) <;> (try split) <;> rfl

theorem run_seen (now : Now) : now.run.seen = now.seen := by
  unfold Now.run; split <;> rfl

theorem leave_seen (now : Now) (how : Ending) : (now.leave how).seen = now.seen := by
  unfold Now.leave
  split <;> (try split) <;> rfl

theorem throw_seen (now : Now) (no : Nat) (e : Err) (by_ : By) :
    (now.throw no e by_).seen = now.seen := by
  unfold Now.throw
  split <;> (try split) <;> rfl

/-- Only `seen` sets the mark. -/
theorem react_seen (now : Now) {e : Event} (other : e ≠ .seen) :
    (now.react e).seen = now.seen := by
  cases e with
  | seen => exact absurd rfl other
  | ended step reply => cases reply <;> rfl
  | left b kind how => exact (leave_seen _ how).trans (reachEnd_seen now)
  | raised no e by_ => exact (throw_seen _ no e by_).trans (run_seen now)
  | noticed no => show (now.notice no).seen = _; unfold Now.notice; split <;> rfl
  | code | began | enter | asked => exact run_seen now
  | clean | release | answered | closed | settled => exact reachEnd_seen now
  | _ => rfl

/-! ## The rules -/

/-- The mark stays as it is, and frames lose no exit to the end of the run. -/
def Keeps (s s' : State) : Prop :=
  (read s'.trace).seen = (read s.trace).seen ∧ (Dooms s.stack → Dooms s'.stack)

/-- The same at the end of a step, where the runner may look. -/
def Ends (s s' : State) : Prop :=
  ((read s'.trace).seen = true → (read s.trace).seen = true ∨ Doomed s') ∧
    (Dooms s.stack → Dooms s'.stack)

theorem Keeps.trans {a b c : State} (h : Keeps a b) (h' : Keeps b c) : Keeps a c :=
  ⟨h'.1.trans h.1, h'.2 ∘ h.2⟩

/-- The mode does not matter to a rule that keeps the mark. -/
theorem Keeps.ends {a b b' : State} (h : Keeps a b) (trace : b'.trace = b.trace := by rfl)
    (stack : b'.stack = b.stack := by rfl) : Ends a b' :=
  ⟨fun seen => .inl (h.1 ▸ trace ▸ seen), stack ▸ h.2⟩

theorem Keeps.then {a b c : State} (h : Keeps a b) (h' : Ends b c) : Ends a c :=
  ⟨fun seen => (h'.1 seen).imp_left (h.1 ▸ ·), h'.2 ∘ h.2⟩

namespace State

theorem keeps_emit (s : State) (e : Event) (other : e ≠ .seen) : Keeps s (s.emit [e]) :=
  ⟨by rw [read_emit]; exact react_seen _ other, id⟩

theorem keeps_notice (s : State) (no : Nat) : Keeps s (s.notice no) := by
  unfold notice
  split
  · exact ⟨rfl, id⟩
  · exact keeps_emit { s with noticed := s.noticed ++ [no] } _ (by simp)

theorem keeps_note (s : State) (es : List (Nat × Err)) : Keeps s (s.note es) := by
  suffices ∀ s : State, Keeps s (es.foldl (fun s e => s.notice e.1) s) from this s
  induction es with
  | nil => exact fun s => ⟨rfl, id⟩
  | cons e es ih => exact fun s => (s.keeps_notice e.1).trans (ih _)

theorem keeps_throw (s : State) (e : Err) (by_ : By) : Keeps s (s.throw e by_) :=
  keeps_emit { s with fresh := s.fresh + 1 } (.raised s.fresh e by_) (by simp)

theorem keeps_report (s : State) (x : Exit) (e : Err) :
    Keeps s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) :=
  (keeps_emit { s with fresh := s.fresh + 1 } (.raised s.fresh e .library) (by simp)).trans
    (keeps_note _ _)

theorem keeps_enter (s : State) (kind : Kind) (frame : Id → Frame) (p : Prog)
    (h : exitsIn (frame s.fresh :: s.stack) = exitsIn s.stack) :
    Keeps s (s.enter kind frame p) :=
  ⟨(keeps_emit { s with fresh := s.fresh + 1 } (.enter s.fresh kind) (by simp)).1,
    fun ⟨x, m, target⟩ => ⟨x, h ▸ m, target⟩⟩

theorem _root_.Cringle.Tracked.Keeps.mk_push (s : State) (f : Frame) (p : Prog)
    (h : ∀ x ∈ exitsIn s.stack, x ∈ exitsIn (f :: s.stack)) : Keeps s (s.push f p) :=
  ⟨rfl, fun ⟨x, m, target⟩ => ⟨x, h x m, target⟩⟩

/-- When the runner looks and sees the cancellation, an exit to the end of the run starts. -/
theorem ends_look (s : State) (o : Out) : Ends s (s.look o) := by
  unfold look
  split
  · exact ⟨fun _ => .inr (.inr (.inl ⟨_, rfl, rfl⟩)), id⟩
  · refine ⟨fun _ => .inr (.inr (.inl ⟨_, rfl, ?_⟩)), id⟩
    split <;> rfl
  · exact ⟨.inl, id⟩

theorem ends_endBlock (s : State) (out : Out) : Ends s (s.endBlock out) := by
  unfold endBlock
  split
  · exact (s.keeps_report _ _).ends
  · exact ((s.keeps_note _).trans (keeps_report _ _ _)).ends
  · exact s.ends_look _

theorem ends_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    Ends s (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (s.keeps_note _).then (ends_look _ _)
    · exact (s.keeps_throw _ _).then (ends_endBlock _ _)
  · exact s.ends_endBlock _

/-- An exit that a cleanup keeps goes on after it. -/
theorem ends_tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) : Ends s (s.tidy id kind owed out errors) ∧
      ∀ x, out = .leave x → x.target = none → Doomed (s.tidy id kind owed out errors) := by
  unfold tidy
  split
  · refine ⟨(s.keeps_emit _ (by simp)).then (ends_finish _ _ _), ?_⟩
    rintro x rfl target
    exact .inr (.inl ⟨x, by simp [finish, endBlock, look], target⟩)
  · rename_i job rest
    have emits : Keeps s (s.emit (job.resource.toList.map (.release · id))) := by
      cases job.resource with
      | none => exact ⟨by rw [read_emit]; rfl, fun dooms => dooms⟩
      | some r => exact s.keeps_emit _ (by simp)
    refine ⟨Keeps.ends (emits.trans (Keeps.mk_push _ _ _ fun x m => ?_)), ?_⟩
    · cases out <;> simp_all [exitsIn]
    · intro x same target
      subst same
      exact .inr (.inr ⟨x, List.mem_cons_self, target⟩)

theorem exitsIn_remember {x : Exit} {k : Stack} (down : goesDown x k = true) :
    x ∈ exitsIn (remember x k) ∧ ∀ y ∈ exitsIn k, y ∈ exitsIn (remember x k) := by
  have keeps (k : Stack) : ∀ y ∈ exitsIn k, y ∈ exitsIn (remember x k) := by
    induction k with
    | nil => simp [exitsIn]
    | cons f k ih =>
      cases f with
      | inFinally id out tail =>
        cases out <;> simp_all [remember, exitsIn]
      | _ => simp_all [remember, exitsIn]
  refine ⟨?_, keeps k⟩
  induction k with
  | nil => simp [remember, exitsIn]
  | cons f k ih =>
    cases f with
    | inFinally id out tail => cases out <;> simp_all [remember, exitsIn, goesDown]
    | cleaning => simp [goesDown] at down
    | _ => simp_all [remember, exitsIn, goesDown]

/-- The exit that a frame holds. -/
def heldExit : Frame → Option Exit
  | .inFinally _ (.leave x) _ | .cleaning _ _ _ (.leave x) _ | .closer x => some x
  | _ => none

theorem exitsIn_cons (f : Frame) (k : Stack) :
    exitsIn (f :: k) = (heldExit f).toList ++ exitsIn k := by
  cases f with
  | inFinally id out => cases out <;> rfl
  | cleaning id kind owed out => cases out <;> rfl
  | _ => rfl

/-- An outcome goes through a frame. If it is an exit to the end of the run, or if the frame
holds one, then that exit goes on. -/
theorem ends_pass (s : State) (o : Out) (f : Frame) (down : ∀ x, o = .leave x →
      goesDown x (f :: s.stack) = true)
    (held : ∀ x, State.heldExit f = some x → f.isCleaning = false → goesDown x s.stack = true) :
    Ends s (s.pass o f) ∧ ∀ x, o = .leave x ∨ heldExit f = some x → x.target = none →
      Doomed (s.pass o f) := by
  have left (e : Event) (other : e ≠ .seen) :
      Ends s (State.emit { s with mode := .out o } [e]) :=
    (keeps_emit { s with mode := .out o } e other).ends
  have goesOn (s' : State) (mode : s'.mode = .out o) (none_ : heldExit f = none) : ∀ x,
      o = .leave x ∨ heldExit f = some x → x.target = none → Doomed s' := by
    rintro x (rfl | h) target
    · exact .inr (.inl ⟨x, mode, target⟩)
    · simp [none_] at h
  cases f with
  | next k => cases o <;> first
      | exact ⟨⟨.inl, id⟩, goesOn _ rfl rfl⟩
      | exact ⟨⟨.inl, id⟩, by simp [heldExit]⟩
  | tryCatch next => cases o <;> first
      | exact ⟨⟨.inl, id⟩, goesOn _ rfl rfl⟩
      | exact ⟨(s.keeps_emit (.caught _) (by simp)).ends rfl rfl, by simp [heldExit]⟩
  | closedCallee x => cases o <;> first
      | exact ⟨⟨.inl, id⟩, goesOn _ rfl rfl⟩
      | exact ⟨⟨.inl, id⟩, by simp [heldExit]⟩
  | handle id => exact ⟨left _ (by simp), goesOn _ rfl rfl⟩
  | replacement id => exact ⟨left _ (by simp), goesOn _ rfl rfl⟩
  | callee id => exact ⟨left _ (by simp), goesOn _ rfl rfl⟩
  | clause id =>
    cases o with
    | leave x => exact ⟨left _ (by simp), goesOn _ rfl rfl⟩
    | _ => exact ⟨(s.keeps_emit _ (by simp)).then (ends_look _ _), by simp [heldExit]⟩
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        by_cases here : to = some id
        · have same : s.pass (.leave (.stop reason to)) (.recover id selects next) =
              s.recovered id reason (selects reason) next := ite_eq_left here
          rw [same]
          refine ⟨?_, by rintro x (h | h) target <;> cases h; simp [Exit.target, here] at target⟩
          unfold recovered
          dsimp only
          refine (s.keeps_emit (.closed id) (by simp)).then ?_
          split
          · exact (keeps_throw _ _ _).then (ends_endBlock _ _)
          · exact (keeps_report _ _ _).ends
          · exact ends_look _ _
          · exact (keeps_enter _ _ _ _ rfl).ends
        · have same : s.pass (.leave (.stop reason to)) (.recover id selects next) =
              State.emit { s with mode := .out (.leave (.stop reason to)) }
                [.left id .recovery .finished] := ite_eq_right here
          rw [same]
          exact ⟨left _ (by simp), goesOn _ rfl rfl⟩
      | _ => exact ⟨left _ (by simp), goesOn _ rfl rfl⟩
    | _ => exact ⟨left _ (by simp), goesOn _ rfl rfl⟩
  | closer y =>
    have doomed (s' : State) (mode : s'.mode = .out (.leave y)) :
        ∀ x, o = .leave x ∨ heldExit (.closer y) = some x → x.target = none → Doomed s' := by
      rintro x (rfl | h) target
      · obtain rfl : y = x := by simpa [goesDown] using down x rfl
        exact .inr (.inl ⟨y, mode, target⟩)
      · obtain rfl : y = x := by simpa [heldExit] using h
        exact .inr (.inl ⟨y, mode, target⟩)
    cases o with
    | thrown no e => exact ⟨(s.keeps_note [(no, e)]).ends, doomed _ rfl⟩
    | _ => exact ⟨⟨.inl, id⟩, doomed _ rfl⟩
  | tryFinally id cleanup tail =>
    refine ⟨((s.keeps_emit (.clean id .plain (why o)) (by simp)).trans
      (Keeps.mk_push _ _ _ fun x m => ?_)).ends, ?_⟩
    · rw [exitsIn_cons]; exact List.mem_append_right _ m
    · rintro x (rfl | h) target
      · exact .inr (.inr ⟨x, List.mem_cons_self, target⟩)
      · simp [heldExit] at h
  | guard id kind owed =>
    cases o with
    | thrown no e =>
      have cleans := (s.keeps_notice no).trans (keeps_emit _ (.clean id kind (.threw no)) (by simp))
      exact ⟨cleans.then (ends_tidy _ _ _ _ _ _).1, by simp [heldExit]⟩
    | value v =>
      exact ⟨(s.keeps_emit (.clean id kind (.returned v)) (by simp)).then
        (ends_tidy _ _ _ _ _ _).1, by simp [heldExit]⟩
    | leave x =>
      refine ⟨(s.keeps_emit (.clean id kind .closing) (by simp)).then
        (ends_tidy _ _ _ _ _ _).1, ?_⟩
      rintro y (h | h) target
      · exact (ends_tidy _ id kind owed (.leave x) []).2 y h target
      · simp [heldExit] at h
  | cleaning id kind owed out errors =>
    have exits (s' : State) (errors : List (Nat × Err)) : ∀ x, o = .leave x ∨
        heldExit (.cleaning id kind owed out errors) = some x → x.target = none →
        Doomed (s'.tidy id kind owed out errors) := by
      rintro x (rfl | h) target
      · simpa [goesDown] using down x rfl
      · refine (s'.ends_tidy id kind owed out errors).2 x ?_ target
        cases out <;> simp_all [heldExit]
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact ⟨(s.keeps_notice no).then (ends_tidy _ _ _ _ _ _).1, by simp [heldExit]⟩
      | thrown no' e' =>
        exact ⟨(s.keeps_note [(no, e)]).then (ends_tidy _ _ _ _ _ _).1, by simp [heldExit]⟩
      | leave y => exact ⟨(s.keeps_note [(no, e)]).then (ends_tidy _ _ _ _ _ _).1, exits _ _⟩
    | _ =>
      cases out with
      | value v => exact ⟨(s.ends_tidy _ _ _ _ _).1, exits _ _⟩
      | thrown no' e' => exact ⟨(s.ends_tidy _ _ _ _ _).1, exits _ _⟩
      | leave y => exact ⟨(s.ends_tidy _ _ _ _ _).1, exits _ _⟩
  | inFinally id out tail =>
    have seen_ (k : Stack) (mode : Mode) (how : Ending) :=
      (keeps_emit { s with stack := k, mode } (.left id .plain how) (by simp)).1
    have here (how : Ending) (o : Out) :
        Ends s (State.emit { s with mode := .out o } [.left id .plain how]) :=
      (keeps_emit { s with mode := .out o } (.left id .plain how) (by simp)).ends
    cases out with
    | leave y =>
      have downY := held y rfl rfl
      have moved := exitsIn_remember downY
      have jumps (how : Ending) (o : Out) :
          Ends s ((s.go (remember y s.stack) (.out o)).emit [.left id .plain how]) :=
        ⟨fun seen => .inl (seen_ _ _ how ▸ seen), fun ⟨x, m, target⟩ => ⟨x, moved.2 x m, target⟩⟩
      cases o with
      | leave x =>
        obtain rfl : y = x := by simpa [goesDown] using down x rfl
        refine ⟨here _ _, ?_⟩
        rintro x h target
        obtain rfl : y = x := by simpa [heldExit] using h
        exact .inr (.inl ⟨y, rfl, target⟩)
      | value v =>
        cases tail with
        | falls =>
          refine ⟨here _ _, ?_⟩
          rintro x h target
          obtain rfl : y = x := by simpa [heldExit] using h
          exact .inr (.inl ⟨y, rfl, target⟩)
        | jumps =>
          refine ⟨jumps _ _, ?_⟩
          rintro x h target
          obtain rfl : y = x := by simpa [heldExit] using h
          exact .inr (.inr ⟨y, moved.1, target⟩)
      | thrown no e =>
        refine ⟨jumps _ _, ?_⟩
        rintro x h target
        obtain rfl : y = x := by simpa [heldExit] using h
        exact .inr (.inr ⟨y, moved.1, target⟩)
    | _ =>
      cases o with
      | value v => cases tail <;> exact ⟨here _ _, by simp [heldExit]⟩
      | thrown no e => exact ⟨here _ _, by simp [heldExit]⟩
      | leave x => exact ⟨here _ _, goesOn _ rfl rfl⟩

theorem ends_start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    {by_ : By} : Ends s (s.start breaks opens by_) := by
  unfold start
  split
  · exact (s.keeps_report _ _).ends
  · exact s.ends_look _
  · exact (s.keeps_throw _ _).ends
  · exact (keeps_emit { s with fresh := s.fresh + 1 } (.began _ _ _) (by simp)).ends

theorem ends_unanswered (s : State) : Ends s s.unanswered := by
  unfold unanswered
  split
  · exact s.ends_start _ none
  · exact (s.keeps_throw _ _).ends

theorem ends_reserve (s : State) {next : Id → State} (goes : ∀ id, Ends s (next id)) :
    Ends s (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact (s.keeps_report _ _).ends
  · exact goes _
  · exact s.ends_unanswered

theorem exitsIn_own (scope : Id) (job : Job) (k : Stack) :
    exitsIn (own scope job k) = exitsIn k := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    simp only [own] at ih
    cases f with
    | guard id kind owed => cases kind <;> simp [own, exitsIn, ih]
    | inFinally id out => cases out <;> simp [own, exitsIn, ih]
    | cleaning id kind owed out => cases out <;> simp [own, exitsIn, ih]
    | _ => simp [own, exitsIn, ih]

theorem keeps_own (s : State) (scope r : Id) (job : Job) :
    Keeps s { s.emit [.owned r scope] with stack := own scope job s.stack } :=
  ⟨(s.keeps_emit (.owned r scope) (by simp)).1,
    fun ⟨x, m, target⟩ => ⟨x, (exitsIn_own scope job s.stack).symm ▸ m, target⟩⟩

theorem ends_begin (s : State) (breaks : Option Err) (p : Prog) : Ends s (s.begin breaks p) := by
  cases p with
  | host => exact s.ends_start _ _
  | acquire release => exact s.ends_reserve fun _ => s.ends_start _ _
  | finalizer cleanup =>
    exact s.ends_reserve fun scope => (s.keeps_own scope s.fresh ⟨s.fresh, cleanup⟩).ends
  | ret v => exact ⟨.inl, id⟩
  | code label => exact (keeps_emit { s with mode := .out (.value 0) } (.code label) (by simp)).ends
  | raise e => exact (s.keeps_throw _ _).ends
  | stop reason =>
    simp only [begin, stop]
    split
    · exact (s.keeps_report _ _).ends
    · exact (s.keeps_emit (.stopped _ _) (by simp)).ends
    · exact (s.keeps_emit (.stopped _ _) (by simp)).ends
    · exact (s.keeps_throw _ _).ends
  | ask key v =>
    simp only [begin, ask]
    split
    · exact (s.keeps_report _ _).ends
    · rename_i id _ clause _ _
      exact ((s.keeps_emit (.asked id) (by simp)).trans
        (Keeps.mk_push _ (.clause id) (clause v) fun _ m => m)).ends
    · exact s.ends_unanswered
  | bind | tryCatch | «forever» => exact ⟨.inl, id⟩
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    simp only [begin]
    refine (keeps_enter _ _ _ _ ?_).ends
    rfl

theorem ends_answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog))) (reply : Reply) :
    Ends s (s.answer step opens reply) := by
  cases reply with
  | pending => exact ⟨.inl, id⟩
  | ok v =>
    have ended := s.keeps_emit (.ended step (.ok v)) (by simp)
    cases opens with
    | none => exact ended.then (ends_look _ _)
    | some pair =>
      exact (ended.trans (keeps_own _ pair.1 step ⟨step, pair.2 v⟩)).then (ends_look _ _)
  | fail e =>
    have ended := s.keeps_emit (.ended step (.fail e)) (by simp)
    unfold answer
    dsimp only
    split
    · split
      · exact ended.then (ends_look _ _)
      · exact (ended.trans (keeps_throw _ _ _)).then (ends_look _ _)
    · exact (ended.trans (keeps_throw _ _ _)).ends

theorem keeps_hear (s : State) (cancel : Option Err) : Keeps s (s.hear cancel) := by
  unfold hear
  split
  · exact keeps_emit { s with aborted := some _ } _ (by simp)
  · exact ⟨rfl, id⟩

end State

/-! ## Every run -/

/-- What `isSound` and `goesDown` say about the exit that a frame holds. -/
theorem goesDown_held {f : Frame} {k : Stack} (sound : isSound (f :: k) = true) :
    ∀ x, State.heldExit f = some x → f.isCleaning = false → goesDown x k = true := by
  intro x held cleans
  cases f with
  | inFinally id out => cases out <;> simp_all [State.heldExit, isSound]
  | cleaning => simp [Frame.isCleaning] at cleans
  | closer y => simp_all [State.heldExit, isSound]
  | _ => simp [State.heldExit] at held

/-- The mark of the reader says that an exit to the end of the run has started. -/
def SeenIsDoomed (s : State) : Prop := (read s.trace).seen = true → Doomed s

theorem seen_step {s : State} (h : SeenIsDoomed s) (inStep : InStep s) (i : Input) :
    SeenIsDoomed (step i s) := by
  have hears := s.keeps_hear i.cancel
  obtain ⟨mode, stack, _⟩ := State.hear_same s i.cancel
  have heard : SeenIsDoomed (s.hear i.cancel) := by
    intro seen
    have := h (hears.1 ▸ seen)
    unfold Doomed at *
    rwa [mode, stack]
  -- While code runs or a step waits, only a frame can hold the exit.
  have runs {s' : State} (ends : Ends (s.hear i.cancel) s')
      (busy : s.mode ≠ .settled ∧ ∀ x, s.mode ≠ .out (.leave x)) : SeenIsDoomed s' := by
    intro seen
    rcases ends.1 seen with seen | doomed
    · rcases heard seen with settled | ⟨x, leaves, _⟩ | dooms
      · exact absurd (mode ▸ settled) busy.1
      · exact absurd (mode ▸ leaves) (busy.2 x)
      · exact .inr (.inr (ends.2 dooms))
    · exact doomed
  unfold step
  split
  · exact h
  · rename_i p ready
    split
    · exact runs (State.ends_look _ _) (by simp [ready])
    · intro seen
      have := h (((State.keeps_emit { s with mode := .run p } .start (by simp)).1) ▸ seen)
      have empty : s.stack = [] := by
        unfold InStep at inStep; rw [ready] at inStep; exact inStep.2.1
      simp [Doomed, Dooms, ready, empty, exitsIn] at this
  · rename_i p run
    exact runs (State.ends_begin _ _ _) (by simp [run])
  · rename_i id opens wait
    exact runs (State.ends_answer _ _ _ _) (by simp [wait])
  · rename_i o out
    have reads := State.inStep_hear inStep (by simp [out]) i.cancel
    rw [out] at mode
    dsimp only
    split
    · exact fun _ => .inl rfl
    · rename_i f k stack
      have sound := reads.isSound
      rw [stack] at sound
      have down : ∀ x, o = .leave x → goesDown x (f :: k) = true := by
        rintro x rfl
        unfold InStep at reads
        rw [mode] at reads
        exact stack ▸ reads.down
      obtain ⟨ends, exits⟩ := State.ends_pass { s.hear i.cancel with stack := k } o f down
        (goesDown_held sound)
      intro seen
      rcases ends.1 seen with seen | doomed
      · rcases heard seen with settled | ⟨x, leaves, target⟩ | ⟨x, m, target⟩
        · simp [mode] at settled
        · exact exits x (.inl (by simpa [mode] using leaves)) target
        · rw [stack, State.exitsIn_cons] at m
          rcases List.mem_append.mp m with m | m
          · exact exits x (.inr (by simpa using m)) target
          · exact .inr (.inr (ends.2 ⟨x, m, target⟩))
      · exact doomed

/-- When the reader says that the runner has seen the cancellation, an exit to the end of the
run is on its way or waits in a frame, or the run has settled. -/
theorem seen_is_doomed (p : Prog) (world : List Input) : SeenIsDoomed (run p world) := by
  have from_ : ∀ s, SeenIsDoomed s → InStep s →
      SeenIsDoomed (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun s h _ => h
    | cons i rest ih => exact fun s h reads => ih _ (seen_step h reads i) (inStep_step reads i)
  exact from_ _ (by intro seen; simp [start, read] at seen) (inStep_run p [])

end Cringle.Tracked
