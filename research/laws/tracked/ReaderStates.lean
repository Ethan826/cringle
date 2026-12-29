import ReaderFrames
/-! What holds between two events of a run, and between two steps.

`InStep` is the invariant between steps. `Mid` and `Leaving` say the same in the middle of a step,
when the machine has recorded one event and not yet the next. Besides the way and the layers,
they keep that the stack is sound, and that the reader lists each error that the library has
caught and that is still on its way. ReaderMatches.lean proves that each rule keeps them. -/
namespace Cringle.Tracked

/-- The reader has this way, and its layers are those of the stack. -/
def At (now : Now) (way : Way) (k : Stack) : Prop :=
  now.way = way ∧ now.layers.map Layer.plainly = layersOf k

/-- An exit goes on, and the reader may lag behind: it learns only from the next event that
closed code has ended. `reachEnd` removes that lag. -/
def LeavesAt (now : Now) (x : Exit) (k : Stack) : Prop :=
  now.reachEnd.way = .leaves x ∧
    now.reachEnd.layers.map Layer.plainly = (layersOf k).dropWhile isClosed

/-! ## One event of the reader -/

/-- What the reader does with one event. -/
def Now.react (now : Now) (e : Event) : Now := (now.before e).next e

theorem read_append (t more : Trace) : read (t ++ more) = more.foldl Now.react (read t) := by
  simp only [read, List.foldl_append]
  rfl

theorem read_emit (s : State) (es : List Event) :
    read (s.emit es).trace = es.foldl Now.react (read s.trace) := read_append _ _

/-- The error on its way, if there is one, is one that the library has caught. -/
def Now.isCaught (now : Now) : Prop := ∀ no e, now.way = .throws no e → now.hasCaught no = true

theorem reachEnd_errors (now : Now) : now.reachEnd.errors = now.errors := by
  unfold Now.reachEnd
  dsimp only
  split <;> (try split) <;> (try simp only [Bool.false_or]) <;> (try split) <;> rfl

theorem reachEnd_canceled (now : Now) : now.reachEnd.canceled = now.canceled := by
  unfold Now.reachEnd
  dsimp only
  split <;> (try split) <;> (try simp only [Bool.false_or]) <;> (try split) <;> rfl

theorem reachEnd_of_closed {now : Now} {x : Exit} {rest : List Layer}
    (layers : now.layers = .closed x :: rest) (caught : now.isCaught) :
    now.reachEnd = { now with way := .leaves x, layers := rest.dropWhile isClosed } := by
  unfold Now.reachEnd
  rw [layers]
  cases way : now.way <;> simp_all [Now.isCaught] <;>
    exact congrArg (List.dropWhile · rest) (funext fun layer => by cases layer <;> rfl)

/-- Without closed code on top, the reader has no lag, unless cleanup of the library threw. -/
theorem reachEnd_of_open {now : Now} (closed : ∀ x rest, now.layers ≠ .closed x :: rest)
    (calm : now.way.error = none ∨ ∀ b kind out failed rest,
      now.layers = .cleaning b kind out failed :: rest → kind.isLibrarys = false) :
    now.reachEnd = now := by
  unfold Now.reachEnd
  dsimp only
  split
  · exact absurd (by assumption) (closed _ _)
  · rename_i layers way
    rcases calm with none | plain
    · simp [way, Way.error] at none
    · simp [plain _ _ _ _ _ layers]
  · rename_i layers way
    rcases calm with none | plain
    · simp [way, Way.error] at none
    · simp [plain _ _ _ _ _ layers]
  · rfl

/-! ## The invariant -/

/-- The errors with these numbers are still on their way. Each has a number of its own, and if
the library has caught it, then the reader lists it. -/
structure Tracks (errors : List (Nat × Err)) (noticed : List Nat) (fresh : Nat)
    (numbers : List Nat) : Prop where
  once : numbers.Nodup
  used : ∀ no ∈ numbers, no < fresh
  caught : ∀ no ∈ numbers, no ∈ noticed → errors.any (·.1 = no) = true
  usedBefore : ∀ no ∈ noticed, no < fresh

/-- In the middle of a step, the reader has no lag. `numbers` are those of the errors on their
way that the stack does not hold. -/
structure Mid (s : State) (way : Way) (numbers : List Nat) : Prop where
  at_ : At (read s.trace) way s.stack
  canceled : (read s.trace).canceled = s.aborted
  sound : isSound s.stack = true
  tracks : Tracks (read s.trace).errors s.noticed s.fresh (numbers ++ numbersIn s.stack)

/-- An exit is on its way, and it can go down the stack. -/
structure Leaving (s : State) (x : Exit) : Prop where
  leaves : LeavesAt (read s.trace) x s.stack
  down : goesDown x s.stack = true
  canceled : (read s.trace).canceled = s.aborted
  sound : isSound s.stack = true
  tracks : Tracks (read s.trace).errors s.noticed s.fresh (numbersIn s.stack)

/-- The invariant between two steps. -/
def InStep (s : State) : Prop :=
  match s.mode with
  | .ready _ => s.trace = [] ∧ s.stack = [] ∧ Mid s .runs []
  | .run _ => Mid s .runs [] ∧ isBare s.stack = true
  | .wait step _ => Mid s (.waits step) [] ∧ isBare s.stack = true
  | .out (.thrown no e) => Mid s (.throws no e) [no]
  | .out (.leave x) => Leaving s x
  | .out (.value _) => (Mid s .runs [] ∧ isBare s.stack = true) ∨
      ∃ x k, s.stack = .closedCallee x :: k ∧ isSound s.stack = true ∧
        Leaving { s with stack := k } x
  | .settled => (read s.trace).layers = [] ∧ s.stack = [] ∧
      (read s.trace).canceled = s.aborted

theorem InStep.isSound {s : State} (h : InStep s) : isSound s.stack = true := by
  unfold InStep at h
  split at h
  · exact h.2.2.sound
  · exact h.1.sound
  · exact h.1.sound
  · exact h.sound
  · exact h.sound
  · rcases h with ⟨mid, _⟩ | ⟨_, _, _, sound, _⟩
    · exact mid.sound
    · exact sound
  · rw [h.2.1]; rfl

namespace Tracks
variable {errors errors' : List (Nat × Err)} {noticed : List Nat} {fresh no : Nat}
  {numbers more : List Nat}

theorem mono (h : Tracks errors noticed fresh more) (sub : numbers.Sublist more) :
    Tracks errors noticed fresh numbers :=
  ⟨h.once.sublist sub, fun no m => h.used no (sub.subset m),
    fun no m => h.caught no (sub.subset m), h.usedBefore⟩

theorem perm (h : Tracks errors noticed fresh more) (same : more.Perm numbers) :
    Tracks errors noticed fresh numbers :=
  ⟨same.nodup_iff.mp h.once, fun no m => h.used no (same.mem_iff.mpr m),
    fun no m => h.caught no (same.mem_iff.mpr m), h.usedBefore⟩

/-- A new error gets a new number. -/
theorem raise (h : Tracks errors noticed fresh numbers) :
    Tracks errors noticed (fresh + 1) (fresh :: numbers) := by
  refine ⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (h.used _ m), h.once⟩, ?_, ?_, ?_⟩
  · intro no m
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.used _ m)
  · intro no m caught
    rcases List.mem_cons.mp m with rfl | m
    · exact absurd (h.usedBefore _ caught) (Nat.lt_irrefl _)
    · exact h.caught _ m caught
  · exact fun no m => Nat.lt_succ_of_lt (h.usedBefore _ m)

theorem later (h : Tracks errors noticed fresh numbers) :
    Tracks errors noticed (fresh + 1) numbers := h.raise.mono (List.sublist_cons_self _ _)

/-- The library catches one, and the reader lists it. -/
theorem notice (h : Tracks errors noticed fresh numbers) (used : no < fresh) (e : Err) :
    Tracks (errors ++ [(no, e)]) (noticed ++ [no]) fresh numbers := by
  refine ⟨h.once, h.used, ?_, ?_⟩
  · intro m mem caught
    rcases List.mem_append.mp caught with caught | caught
    · simp [h.caught m mem caught]
    · simp_all
  · intro m caught
    rcases List.mem_append.mp caught with caught | caught
    · exact h.usedBefore m caught
    · simp_all

/-- Errors that are no longer on their way may leave the list. -/
theorem drop {gone : List Nat} {keep : Nat × Err → Bool}
    (h : Tracks errors noticed fresh (gone ++ numbers))
    (keeps : ∀ e, e.1 ∉ gone → keep e = true) :
    Tracks (errors.filter keep) noticed fresh numbers := by
  have rest := h.mono (List.sublist_append_right gone numbers)
  refine ⟨rest.once, rest.used, ?_, rest.usedBefore⟩
  intro no m caught
  have listed := rest.caught no m caught
  simp only [List.any_eq_true, decide_eq_true_eq] at listed ⊢
  obtain ⟨e, mem, rfl⟩ := listed
  refine ⟨e, List.mem_filter.mpr ⟨mem, keeps e fun g => ?_⟩, rfl⟩
  exact (List.nodup_append.mp h.once).2.2 _ g _ m rfl

end Tracks

namespace State

/-! ## Rules that report -/

/-- `Mid` does not look at the mode or at the errors of the exit. -/
theorem _root_.Cringle.Tracked.Mid.of {s s' : State} {way : Way} {numbers : List Nat}
    (h : Mid s way numbers) (trace : s'.trace = s.trace := by rfl)
    (stack : s'.stack = s.stack := by rfl) (aborted : s'.aborted = s.aborted := by rfl)
    (noticed : s'.noticed = s.noticed := by rfl) (fresh : s'.fresh = s.fresh := by rfl) :
    Mid s' way numbers := by
  obtain ⟨a, b, c, d⟩ := h
  constructor <;> simp_all

theorem _root_.Cringle.Tracked.Leaving.of {s s' : State} {x : Exit}
    (h : Leaving s x) (trace : s'.trace = s.trace := by rfl)
    (stack : s'.stack = s.stack := by rfl) (aborted : s'.aborted = s.aborted := by rfl)
    (noticed : s'.noticed = s.noticed := by rfl) (fresh : s'.fresh = s.fresh := by rfl) :
    Leaving s' x := by
  obtain ⟨a, b, c, d, e⟩ := h
  constructor <;> simp_all

theorem fresh_notice (s : State) (no : Nat) : (s.notice no).fresh = s.fresh := by
  unfold notice; split <;> rfl

theorem stack_notice (s : State) (no : Nat) : (s.notice no).stack = s.stack := by
  unfold notice; split <;> rfl

theorem aborted_notice (s : State) (no : Nat) : (s.notice no).aborted = s.aborted := by
  unfold notice; split <;> rfl

/-- The library catches the error that is on its way. -/
theorem mid_notice {s : State} {way : Way} {no : Nat} {e : Err} {numbers : List Nat}
    (h : Mid s way (no :: numbers)) (error : way = .throws no e ∨ way = .held no e) :
    ∃ way', (way' = .throws no e ∨ way' = .held no e) ∧
      Mid (s.notice no) way' (no :: numbers) ∧ (read (s.notice no).trace).isCaught := by
  unfold notice
  split
  · rename_i caught
    refine ⟨way, error, h, ?_⟩
    intro no' e' way'
    have : no = no' := by rcases error with rfl | rfl <;> simp_all [h.at_.1]
    subst this
    exact h.tracks.caught no (by simp) (by simpa using caught)
  · refine ⟨.held no e, .inr rfl, ?_⟩
    have reads : read (emit { s with noticed := s.noticed ++ [no] } [.noticed no]).trace =
        { read s.trace with
          errors := (read s.trace).errors ++ [(no, e)], way := .held no e } := by
      rw [read_emit]
      rcases error with rfl | rfl <;>
        simp [Now.react, Now.before, Now.next, Now.notice, h.at_.1]
    refine ⟨⟨?_, ?_, h.sound, ?_⟩, ?_⟩
    · rw [reads]; exact ⟨rfl, h.at_.2⟩
    · rw [reads]; exact h.canceled
    · rw [reads]; exact h.tracks.notice (h.tracks.used no (by simp)) e
    · rw [reads]; intro _ _ way'; simp at way'

/-- An exit goes on from code that it does not close. -/
theorem leaving_of_mid {s : State} {x : Exit} (h : Mid s (.leaves x) [])
    (down : goesDown x s.stack = true) : Leaving s x := by
  refine ⟨?_, down, h.canceled, h.sound, h.tracks⟩
  obtain ⟨way, layers⟩ := h.at_
  cases stack : (read s.trace).layers with
  | nil =>
    rw [LeavesAt, reachEnd_of_open (by simp [stack]) (.inr (by simp [stack])), ← layers, stack]
    exact ⟨way, rfl⟩
  | cons layer rest =>
    by_cases closed : ∃ y, layer = .closed y
    · obtain ⟨y, rfl⟩ := closed
      have same : y = x := by
        exact closed_of_goesDown down (by rw [← layers, stack]; rfl)
      subst same
      rw [LeavesAt, reachEnd_of_closed stack (by intro _ _; simp [way]), ← layers, stack]
      exact ⟨rfl, dropClosed_plainly _⟩
    · rw [LeavesAt, reachEnd_of_open (by simp_all) (.inl (by simp [way, Way.error])), ← layers,
        stack]
      exact ⟨way, by cases layer <;> first | rfl | exact absurd ⟨_, rfl⟩ closed⟩

/-- An exit goes on from code that it closed. -/
theorem leaving_of_closed {s : State} {x : Exit} {rest : List Layer}
    (layers : (read s.trace).layers = .closed x :: rest) (caught : (read s.trace).isCaught)
    (below : rest.map Layer.plainly = layersOf s.stack ∨
      .closed x :: rest.map Layer.plainly = layersOf s.stack)
    (down : goesDown x s.stack = true) (canceled : (read s.trace).canceled = s.aborted)
    (sound : isSound s.stack = true)
    (tracks : Tracks (read s.trace).errors s.noticed s.fresh (numbersIn s.stack)) :
    Leaving s x := by
  refine ⟨?_, down, canceled, sound, tracks⟩
  rw [LeavesAt, reachEnd_of_closed layers caught]
  exact ⟨rfl, (dropClosed_plainly _).trans
    (by rcases below with below | below <;> rw [← below] <;> rfl)⟩

/-- The library reports that closed code may not go on, and the exit goes on. -/
theorem leaving_report {s : State} {way : Way} {x : Exit} {e : Err}
    (h : Mid s way []) (runs : ∀ y, way ≠ .leaves y)
    (closed : closedBy (layersOf s.stack) = some x) (down : goesDown x s.stack = true)
    (refusal : isRefusal e .library = true) :
    Leaving ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) x := by
  have reads : read ({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).trace =
      { read s.trace with
        way := .held s.fresh e, layers := .closed x :: (read s.trace).layers } := by
    have closed' : closedBy (read s.trace).layers = some x := by
      rw [← closedBy_plainly, h.at_.2, closed]
    have run : (read s.trace).run = { read s.trace with way := .runs } := by
      unfold Now.run
      split
      · exact absurd (h.at_.1.symm.trans (by assumption)) (runs _)
      · rfl
    have refuses : e = .refused ∨ e = .endedEarly := by simpa [isRefusal] using refusal
    rw [read_emit]
    rcases refuses with rfl | rfl <;>
      simp [Now.react, Now.before, Now.next, run, Now.throw, closed', isRefusal]
  have fresh : s.fresh ∉ s.noticed := fun m => Nat.lt_irrefl _ (h.tracks.usedBefore _ m)
  let raised := { s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]
  have notices : raised.notice s.fresh =
      { raised with noticed := raised.noticed ++ [s.fresh] }.emit [.noticed s.fresh] :=
    ite_eq_right (by simpa [raised, emit] using fresh)
  have reads' : read (raised.notice s.fresh).trace =
      { read s.trace with
        way := .held s.fresh e, layers := .closed x :: (read s.trace).layers
        errors := (read s.trace).errors ++ [(s.fresh, e)] } := by
    rw [notices, read_emit]
    simp only [raised, reads]
    rfl
  have leaving : Leaving (raised.notice s.fresh) x := by
    refine leaving_of_closed (rest := (read s.trace).layers) ?_ ?_ (.inl ?_) ?_ ?_ ?_ ?_
    · rw [reads']
    · simp [reads', Now.isCaught]
    · rw [notices]; exact h.at_.2
    · rw [notices]; exact down
    · rw [reads', notices]; exact h.canceled
    · rw [notices]; exact h.sound
    · rw [reads', notices]; exact h.tracks.later.notice (Nat.lt_succ_self _) e
  exact leaving.of

end State
end Cringle.Tracked
