import ReaderRules
/-! The reader and the machine agree.

`Matches` says where the reader stands when the machine has a given mode and stack.
`reader_matches` proves it after any number of steps of any run. The proof keeps `InStep`, which
says more (ReaderStates.lean). Nothing here depends on a claim. -/
namespace Cringle.Tracked

/-- Where the reader stands, for each mode of the machine. -/
def Matches (now : Now) (s : State) : Prop :=
  now.canceled = s.aborted ∧
  match s.mode with
  -- Nothing has happened.
  | .ready _ => now = {} ∧ s.stack = []
  -- Code runs in the innermost layer.
  | .run _ => At now .runs s.stack
  -- The runner waits for this very step.
  | .wait step _ => At now (.waits step) s.stack
  -- This very error is on its way.
  | .out (.thrown no e) => At now (.throws no e) s.stack
  -- This very exit is on its way, but for the lag.
  | .out (.leave x) => LeavesAt now x s.stack
  | .out (.value _) =>
    match s.stack with
    -- A generator returned to a caller that stays closed. The reader knows at once that the
    -- exit goes on, and the machine learns it from the mark in its next step.
    | .closedCallee x :: k => LeavesAt now x k
    -- Code has returned a value, and what waits for it runs next.
    | k => At now .runs k
  -- Every layer has ended.
  | .settled => now.layers = [] ∧ s.stack = []

theorem InStep.matches {s : State} (h : InStep s) : Matches (read s.trace) s := by
  unfold InStep at h
  unfold Matches
  split at h <;> rename_i mode <;> simp only [mode]
  · exact ⟨h.2.2.canceled, by simp [h.1, read], h.2.1⟩
  · exact ⟨h.1.canceled, h.1.at_⟩
  · exact ⟨h.1.canceled, h.1.at_⟩
  · exact ⟨h.canceled, h.at_⟩
  · exact ⟨h.canceled, h.leaves⟩
  · rcases h with ⟨mid, bare⟩ | ⟨x, k, stack, _, leaving⟩
    · refine ⟨mid.canceled, ?_⟩
      split
      · simp_all [isBare]
      · exact mid.at_
    · simp only [stack]
      exact ⟨leaving.canceled, leaving.leaves⟩
  · exact ⟨h.2.2, h.1, h.2.1⟩

namespace State

/-! ## An outcome goes through one frame -/

theorem top_body {now : Now} {id : Id} {kind : Kind} {below : List Layer}
    (h : now.layers.map Layer.plainly = .body id kind :: below) :
    ∃ rest, now.layers = .body id kind :: rest ∧ rest.map Layer.plainly = below := by
  obtain ⟨top, rest, layers, plainly, below⟩ := layers_cons h
  cases top <;> simp [Layer.plainly] at plainly
  obtain ⟨rfl, rfl⟩ := plainly
  exact ⟨rest, layers, below⟩

/-- A block catches the error that leaves its body, and nothing else. -/
def catchOut (s : State) : Out → State
  | .thrown no _ => s.notice no
  | _ => s

theorem stack_catchOut (s : State) (o : Out) : (s.catchOut o).stack = s.stack := by
  cases o <;> first | rfl | exact stack_notice _ _

/-- The cleanup of `scoped` or `ensuring` is about to start. An error that leaves the body is
caught first. -/
theorem opens_guard {s : State} {id : Id} {kind : Kind} {owed : List Job} {o : Out} {k : Stack}
    (h : InStep s) (mode : s.mode = .out o) (stack : s.stack = .guard id kind owed :: k) :
    Opens (catchOut { s with stack := k } o) id kind o := by
  cases o with
  | thrown no e =>
    have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using h
    obtain ⟨way, error, mid, _⟩ := mid_notice mid (.inl rfl)
    have stack' : (s.notice no).stack = .guard id kind owed :: k :=
      (stack_notice s no).trans stack
    have moved : State.notice { s with stack := k } no = { s.notice no with stack := k } := by
      unfold notice; split <;> rfl
    obtain ⟨⟨way_, layers⟩, canceled, _, tracks⟩ := mid
    rw [stack'] at layers tracks
    obtain ⟨rest, layers', _⟩ := top_body layers
    have lag : (read (s.notice no).trace).reachEnd = read (s.notice no).trace := by
      refine reachEnd_of_open ?_ (.inr ?_) <;> simp [layers']
    show Opens (State.notice { s with stack := k } no) id kind _
    rw [moved]
    refine ⟨?_, lag.symm ▸ layers, canceled, tracks⟩
    show (read (s.notice no).trace).reachEnd.way.out _ = _
    rw [lag, way_]
    rcases error with rfl | rfl <;> rfl
  | _ => exact opens_of_reaches (reaches_of_good h mode stack rfl) rfl rfl

/-- The cleanup of a scope has started. -/
theorem cleaned_scope {s : State} {id : Id} {owed : List Job} {o : Out}
    (opens : Opens s id .scope o)
    (sound : isSound (.cleaning id .scope owed o [] :: s.stack) = true) :
    Cleaned (s.emit [.clean id .scope (why o)]) (.cleaning id .scope owed o []) := by
  have numbers : numbersIn (.cleaning id .scope owed o [] :: s.stack) =
      o.numbers ++ numbersIn s.stack := by cases o <;> rfl
  have layers : layersOf (.cleaning id .scope owed o [] :: s.stack) =
      .cleaning id .scope o [] :: layersOf s.stack := by cases o <;> rfl
  obtain ⟨⟨way, layers_⟩, canceled, _, tracks⟩ :=
    opens.mid layers sound numbers [] rfl s.mode
  refine ⟨?_, canceled, sound, tracks⟩
  have lag : (read (s.emit [.clean id .scope (why o)]).trace).reachEnd =
      read (s.emit [.clean id .scope (why o)]).trace := by
    refine reachEnd_of_open ?_ (.inl ?_)
    · intro x rest same
      rw [layers] at layers_
      have := congrArg (List.map Layer.plainly) same
      simp [layers_, Layer.plainly] at this
    · exact (congrArg Way.error way).trans rfl
  exact lag.symm ▸ ⟨way, layers_⟩

/-- The cleanup of `scoped` or `ensuring` starts. An error that leaves the body is caught first. -/
theorem inStep_guard {s : State} {id : Id} {kind : Kind} {owed : List Job} {o : Out} {k : Stack}
    (h : InStep s) (mode : s.mode = .out o) (stack : s.stack = .guard id kind owed :: k) :
    InStep ({ s with stack := k }.pass o (.guard id kind owed)) := by
  have reaches := reaches_of_good h mode stack rfl
  have down : CanGo o k := fun x same => by simpa [goesDown] using reaches.down x same
  have sound := reaches.sound
  have opens := opens_guard h mode stack
  have stack_ := stack_catchOut { s with stack := k } o
  suffices ∀ s' : State, Opens s' id kind o → s'.stack = k →
      InStep ((s'.emit [.clean id kind (why o)]).tidy id kind owed o []) by
    cases o <;> exact this _ opens stack_
  clear opens stack_
  rintro s' opens rfl
  have downs : (match (generalizing := false) o with
      | .leave x => goesDown x s'.stack
      | _ => true) = true := by
    cases o <;> first | rfl | exact down _ rfl
  have numbers (owed : List Job) : numbersIn (.cleaning id kind owed o [] :: s'.stack) =
      o.numbers ++ numbersIn s'.stack := by cases o <;> rfl
  have layers (owed : List Job) : layersOf (.cleaning id kind owed o [] :: s'.stack) =
      .cleaning id kind o [] :: layersOf s'.stack := by cases o <;> rfl
  cases kind with
  | «scope» =>
    have sound' : isSound (.cleaning id .scope owed o [] :: s'.stack) = true := by
      simp only [isSound, Bool.and_eq_true] at sound ⊢
      exact ⟨⟨⟨⟨⟨rfl, sound.1.1⟩, rfl⟩, downs⟩, sound.1.2⟩, sound.2⟩
    exact inStep_tidy (cleaned_scope opens sound')
  | «ensuring» =>
    match owed, sound with
    | [⟨none, cleanup⟩], sound =>
      have sound' : isSound (.cleaning id .ensuring [] o [] :: s'.stack) = true := by
        simp only [isSound, Bool.and_eq_true] at sound ⊢
        exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, downs⟩, sound.1⟩, sound.2⟩
      have mid := opens.mid (layers []) sound' (numbers []) [] rfl (.run cleanup)
      exact ⟨mid.of (List.append_nil _), rfl⟩
  | _ => simp [isSound] at sound

/-- The state and the errors of a block after a piece of its cleanup. After a success the block
keeps an error of the piece. Beside another exit, the run notes it. -/
def PieceOver (s : State) (o out : Out) (errors : List (Nat × Err)) (s' : State)
    (errors' : List (Nat × Err)) : Prop :=
  match o, out with
  | .thrown no e, .value _ => s' = s.notice no ∧ errors' = errors ++ [(no, e)]
  | .thrown no e, _ => s' = s.note [(no, e)] ∧ errors' = errors
  | _, _ => s' = s ∧ errors' = errors

/-- The same as `cleaned_piece_listed` below, and it also says what the new state is. If the library
had caught every error that the block keeps, it has caught the new one too. -/
theorem cleaned_piece_exactly {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (h : InStep s) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k) :
    ∃ s' errors', Cleaned s' (.cleaning id kind owed out errors') ∧
      { s with stack := k }.pass o (.cleaning id kind owed out errors) =
        s'.tidy id kind owed out errors' ∧
      (∃ caught, s'.trace = s.trace ++ caught ∧ ∀ e ∈ caught, ∃ no, e = .noticed no) ∧
      ((∀ v, out = .value v → ∀ e ∈ errors, e.1 ∈ s.noticed) →
        ∀ v, out = .value v → ∀ e ∈ errors', e.1 ∈ s'.noticed) ∧
      PieceOver { s with stack := k } o out errors s' errors' := by
  have noticed (no : Nat) : ∃ caught, (s.notice no).trace = s.trace ++ caught ∧
      ∀ e ∈ caught, ∃ no, e = Event.noticed no := by
    unfold notice
    split
    · exact ⟨[], by simp⟩
    · exact ⟨[.noticed no], rfl, by simp⟩
  unfold InStep at h
  rw [mode] at h
  cases o with
  | value v =>
    rcases h with ⟨⟨at_, canceled, sound, tracks⟩, _⟩ | ⟨x, k', stack', _⟩
    · rw [stack] at at_ sound tracks
      obtain ⟨top, rest, layers, plainly, _⟩ := layers_cons at_.2
      obtain ⟨failed, rfl, _⟩ := plainly_cleaning plainly
      have lag : (read s.trace).reachEnd = read s.trace :=
        reachEnd_of_open (by simp [layers]) (.inl (by rw [at_.1]; rfl))
      refine ⟨{ s with stack := k }, errors, ⟨lag.symm ▸ at_, canceled, sound, tracks⟩, ?_,
        ⟨[], by simp⟩, fun h => h, rfl, rfl⟩
      cases out <;> rfl
    · simp [stack] at stack'
  | leave x =>
    have down := h.down
    simp [stack, goesDown] at down
  | thrown no e =>
    obtain ⟨way, error, mid, caught⟩ := mid_notice h (.inl rfl)
    have stack' := (stack_notice s no).trans stack
    have moved : State.notice { s with stack := k } no = { s.notice no with stack := k } := by
      unfold notice; split <;> rfl
    obtain ⟨⟨way_, layers⟩, canceled, sound, tracks⟩ := mid
    rw [stack'] at layers sound tracks
    obtain ⟨top, rest, layers', plainly, below⟩ := layers_cons layers
    obtain ⟨failed, rfl, failed_⟩ := plainly_cleaning plainly
    have librarys : kind.isLibrarys = true := by simp_all [isSound]
    have reached : (read (s.notice no).trace).reachEnd = { read (s.notice no).trace with
        way := .runs, layers := .cleaning id kind out (failed ++ [no]) :: rest } := by
      unfold Now.reachEnd
      rcases error with rfl | rfl <;> simp [layers', way_, librarys, caught no e]
    have cleaned (errors' : List (Nat × Err))
        (errors_ : failedOf out errors' = failedOf out errors ++ failedOf out [(no, e)]) :
        Cleaned { s.notice no with stack := k } (.cleaning id kind owed out errors') := by
      refine ⟨⟨congrArg Now.way reached, ?_⟩, canceled, ?_, ?_⟩
      · refine (congrArg (fun now => now.layers.map Layer.plainly) reached).trans ?_
        rw [layersOf, List.map_cons, below, errors_]
        cases out <;> simp_all [Layer.plainly, failedOf]
      · simpa [isSound] using sound
      · cases out with
        | value v =>
          refine tracks.perm ?_
          have errors_ : errors'.map (·.1) = errors.map (·.1) ++ [no] := by
            simpa [failedOf] using errors_
          simp only [numbersIn, failedOf, Out.numbers, List.append_nil, errors_, List.append_assoc]
          exact (List.perm_middle (a := no) (l₁ := errors.map (·.1))).symm
        | _ => exact tracks.mono (List.sublist_cons_self _ _)
    cases out with
    | value v =>
      refine ⟨_, _, cleaned (errors ++ [(no, e)]) (by simp [failedOf]), by rw [← moved]; rfl,
        noticed no, fun listed _ _ e' m => ?_, moved.symm, rfl⟩
      have grows : s.noticed ⊆ (s.notice no).noticed ∧ no ∈ (s.notice no).noticed := by
        unfold notice
        split <;> simp_all [emit]
      rcases List.mem_append.mp m with m | m
      · exact grows.1 (listed v rfl e' m)
      · obtain rfl := List.mem_singleton.mp m
        exact grows.2
    | _ =>
      obtain ⟨a, b, c, d⟩ := moved ▸ cleaned errors rfl
      exact ⟨State.note { s with stack := k } [(no, e)], errors, ⟨a, b, c, d⟩, rfl,
        by have := noticed no; rwa [show (s.notice no).trace =
          (State.notice { s with stack := k } no).trace by rw [moved]] at this,
        by simp, rfl, rfl⟩

/-- A piece of the library's cleanup is over, and the block tidies up. If the
library had caught every error that the block keeps, it has caught the new one too. -/
theorem cleaned_piece_listed {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (h : InStep s) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k) :
    ∃ s' errors', Cleaned s' (.cleaning id kind owed out errors') ∧
      { s with stack := k }.pass o (.cleaning id kind owed out errors) =
        s'.tidy id kind owed out errors' ∧
      (∃ caught, s'.trace = s.trace ++ caught ∧ ∀ e ∈ caught, ∃ no, e = .noticed no) ∧
      ((∀ v, out = .value v → ∀ e ∈ errors, e.1 ∈ s.noticed) →
        ∀ v, out = .value v → ∀ e ∈ errors', e.1 ∈ s'.noticed) :=
  have ⟨s', errors', cleaned, same, trace, listed, _⟩ := cleaned_piece_exactly h mode stack
  ⟨s', errors', cleaned, same, trace, listed⟩

/-- The same without the part about the errors that the block keeps. -/
theorem cleaned_piece {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (h : InStep s) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k) :
    ∃ s' errors', Cleaned s' (.cleaning id kind owed out errors') ∧
      { s with stack := k }.pass o (.cleaning id kind owed out errors) =
        s'.tidy id kind owed out errors' ∧
      ∃ caught, s'.trace = s.trace ++ caught ∧ ∀ e ∈ caught, ∃ no, e = .noticed no := by
  obtain ⟨s', errors', cleaned, same, caught, _⟩ := cleaned_piece_listed h mode stack
  exact ⟨s', errors', cleaned, same, caught⟩

theorem inStep_cleaning {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (h : InStep s) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k) :
    InStep ({ s with stack := k }.pass o (.cleaning id kind owed out errors)) := by
  obtain ⟨_, _, cleaned, same, _⟩ := cleaned_piece h mode stack
  exact same ▸ inStep_tidy cleaned

/-- A generator ends. If its caller stays closed, the exit goes on. -/
theorem inStep_callee {s : State} {id : Id} {o : Out} {k : Stack} (h : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = .callee id :: k) :
    InStep ({ s with stack := k }.pass o (.callee id)) := by
  have reaches := reaches_of_good h mode stack rfl
  have down : CanGo o k := fun x same => by simpa [goesDown] using reaches.down x same
  by_cases marked : ∃ x k', k = .closedCallee x :: k'
  · obtain ⟨x, k', rfl⟩ := marked
    obtain ⟨⟨way, layers⟩, canceled, sound, _, tracks⟩ := reaches
    have shut : isShut x k' = true ∧ isSound k' = true := by simpa [isSound] using sound
    obtain ⟨rest, layers, marks⟩ := top_body (below := .closedCaller x :: layersOf k') layers
    obtain ⟨top, rest, rfl, plainly, below⟩ :=
      layers_cons (now := { layers := rest }) marks
    obtain rfl : top = .closedCaller x := by cases top <;> simp_all [Layer.plainly]
    have reads : read (s.emit [.left id .generator .finished]).trace =
        { (read s.trace).reachEnd with
          layers := rest
          way := if (Way.after o) matches .throws .. then .after o else .leaves x } := by
      rw [read_emit]
      show (read s.trace).reachEnd.leave .finished = _
      generalize (read s.trace).reachEnd = now at way layers
      obtain ⟨_, _, _, _, _⟩ := now
      dsimp only at way layers
      subst way layers
      rfl
    have mid (way : Way) (same : way = if (Way.after o) matches .throws .. then .after o
        else .leaves x) (stack' : Stack) (sound : isSound stack' = true)
        (layers : layersOf stack' = layersOf k') (numbers : numbersIn stack' = numbersIn k') :
        Mid { s.emit [.left id .generator .finished] with stack := stack' } way o.numbers := by
      refine ⟨reads ▸ ⟨same.symm, below.trans layers.symm⟩,
        (congrArg Now.canceled reads).trans ((reachEnd_canceled _).trans canceled), sound, ?_⟩
      show Tracks (read (s.emit [.left id .generator .finished]).trace).errors _ _
        (_ ++ numbersIn stack')
      rw [reads, numbers]
      exact (reachEnd_errors (read s.trace)).symm ▸ tracks
    cases o with
    | value v =>
      exact .inr ⟨x, k', rfl, isSound_tail sound, (leaving_of_mid (mid _ rfl k' shut.2 rfl rfl)
        (goesDown_of_isShut shut.1)).of⟩
    | thrown no e => exact (mid _ rfl (.closedCallee x :: k') (isSound_tail sound) rfl rfl).of
    | leave y =>
      obtain rfl : x = y := by have := down y rfl; simp_all [goesDown]
      exact (leaving_of_mid (mid _ rfl (.closedCallee x :: k') (isSound_tail sound) rfl rfl)
        (down x rfl)).of
  · have bare : isBare k = true := by
      cases k with
      | nil => rfl
      | cons f k => cases f <;> first | rfl | exact absurd ⟨_, _, rfl⟩ marked
    have unmarked : markOf k = [] := by
      cases k with
      | nil => rfl
      | cons f k => cases f <;> first | rfl | simp [isBare] at bare
    exact inStep_of_passes (passes_left reaches (by simp [layersOf, unmarked]) down bare rfl)

/-- Code that the reader does not see gets the outcome. -/
theorem inStep_unseen {s : State} {o : Out} {f : Frame} {k : Stack} (h : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = f :: k)
    (unseen : (∃ next, f = .next next) ∨ (∃ next, f = .tryCatch next) ∨
      (∃ x, f = .closedCallee x) ∨ ∃ x, f = .closer x) :
    InStep ({ s with stack := k }.pass o f) := by
  unfold InStep at h
  rw [mode] at h
  have bareBelow (waits : (∃ next, f = .next next) ∨ ∃ next, f = .tryCatch next)
      (sound : isSound (f :: k) = true) : isBare k = true := by
    rcases waits with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all [isSound]
  have silent : numbersIn (f :: k) = numbersIn k := by
    rcases unseen with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  cases o with
  | value v =>
    rcases h with ⟨⟨at_, canceled, sound, tracks⟩, bare⟩ | ⟨x, k', stack', _, leaving⟩
    · rw [stack] at at_ sound tracks bare
      rw [silent] at tracks
      have mid (layers : layersOf (f :: k) = layersOf k) (mode : Mode) :
          Mid { s with stack := k, mode } .runs [] :=
        ⟨⟨at_.1, at_.2.trans layers⟩, canceled, isSound_tail sound, tracks⟩
      rcases unseen with ⟨next, rfl⟩ | ⟨next, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨mid rfl _, bareBelow (.inl ⟨_, rfl⟩) sound⟩
      · exact .inl ⟨mid rfl _, bareBelow (.inr ⟨_, rfl⟩) sound⟩
      · simp [isBare] at bare
      · obtain ⟨top, rest, layers, plainly, below⟩ := layers_cons at_.2
        obtain rfl : top = .closed x := by cases top <;> simp_all [Layer.plainly]
        simp only [isSound, Bool.and_eq_true] at sound
        exact (leaving_of_closed (s := { s with stack := k }) layers
          (by intro _ _ way; simp [at_.1] at way) (.inl below) sound.1.2 canceled sound.2 tracks).of
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (stack.symm.trans stack')
      exact leaving.of
  | thrown no e =>
    rcases unseen with ⟨next, rfl⟩ | ⟨next, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨at_, canceled, sound, tracks⟩ := h
      rw [stack] at at_ sound tracks
      exact ⟨at_, canceled, isSound_tail sound, tracks⟩
    · obtain ⟨at_, canceled, sound, tracks⟩ := h
      rw [stack] at at_ sound tracks
      have reads : read (s.emit [.caught no]).trace = { read s.trace with
          way := .runs, errors := (read s.trace).errors.filter (·.1 ≠ no) } := by
        rw [read_emit]; rfl
      refine ⟨⟨reads ▸ ⟨rfl, at_.2⟩, reads ▸ canceled, isSound_tail sound, reads ▸ ?_⟩, ?_⟩
      · exact Tracks.drop (gone := [no]) tracks (by simp)
      · exact bareBelow (.inr ⟨_, rfl⟩) sound
    · obtain ⟨at_, canceled, sound, tracks⟩ := h
      rw [stack] at at_ sound tracks
      exact ⟨at_, canceled, isSound_tail sound, tracks⟩
    · obtain ⟨way, error, mid, caught⟩ := mid_notice h (.inl rfl)
      have stack' := (stack_notice s no).trans stack
      have moved : State.notice { s with stack := k } no = { s.notice no with stack := k } := by
        unfold notice; split <;> rfl
      obtain ⟨⟨way_, layers⟩, canceled, sound, tracks⟩ := mid
      rw [stack'] at layers sound tracks
      obtain ⟨top, rest, layers, plainly, below⟩ := layers_cons layers
      obtain rfl : top = .closed x := by cases top <;> simp_all [Layer.plainly]
      simp only [isSound, Bool.and_eq_true] at sound
      have leaving : Leaving { s.notice no with stack := k } x :=
        leaving_of_closed layers caught (.inl below) sound.1.2 canceled sound.2
          (tracks.mono (List.sublist_cons_self _ _))
      exact (moved ▸ leaving).of
  | leave y =>
    obtain ⟨⟨way, layers⟩, down, canceled, sound, tracks⟩ := h
    rw [stack] at layers down sound tracks
    rw [silent] at tracks
    have sound' := isSound_tail sound
    rcases unseen with ⟨next, rfl⟩ | ⟨next, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨⟨way, layers⟩, down, canceled, sound', tracks⟩
    · exact ⟨⟨way, layers⟩, down, canceled, sound', tracks⟩
    · have down' : goesDown y k = true := by simp_all [goesDown]
      exact ⟨⟨way, layers⟩, down', canceled, sound', tracks⟩
    · obtain rfl : x = y := by simpa [goesDown] using down
      have down' : goesDown x k = true := by simp_all [isSound]
      exact ⟨⟨way, layers⟩, down', canceled, sound', tracks⟩

/-- A clause is over, and its outcome goes on. -/
theorem passes_answered {s : State} {id : Id} {o : Out} {k : Stack} (h : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = .clause id :: k) :
    Passes (State.emit { s with stack := k } [.answered id (why o)]) o := by
  have reaches := reaches_of_good h mode stack rfl
  refine passes_of_reaches reaches (by rw [read_emit]; rfl) rfl ?_ ?_ rfl
  · exact fun x same => by simpa [goesDown] using reaches.down x same
  · have := reaches.sound
    simp_all [isSound]

/-- Every frame keeps the invariant. -/
theorem inStep_pass {s : State} {o : Out} {f : Frame} {k : Stack} (h : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = f :: k) :
    InStep ({ s with stack := k }.pass o f) := by
  have left {id : Id} {kind : Kind} (plain : isPlainFrame f = true)
      (layers : layersOf (f :: k) = .body id kind :: layersOf k)
      (down : ∀ x, o = .leave x → goesDown x (f :: k) = true → goesDown x k = true)
      (bare : isSound (f :: k) = true → isBare k = true)
      (numbers : numbersIn (f :: k) = numbersIn k) :
      InStep { State.emit { s with stack := k } [.left id kind .finished] with
        mode := .out o } := by
    have reaches := reaches_of_good h mode stack plain
    exact inStep_of_passes (passes_left reaches layers
      (fun x same => down x same (reaches.down x same)) (bare reaches.sound) numbers)
  cases f with
  | next next => exact inStep_unseen h mode stack (.inl ⟨_, rfl⟩)
  | tryCatch next => exact inStep_unseen h mode stack (.inr (.inl ⟨_, rfl⟩))
  | closedCallee x => exact inStep_unseen h mode stack (.inr (.inr (.inl ⟨_, rfl⟩)))
  | closer x => exact inStep_unseen h mode stack (.inr (.inr (.inr ⟨_, rfl⟩)))
  | guard id kind owed => exact inStep_guard h mode stack
  | cleaning id kind owed out errors => exact inStep_cleaning h mode stack
  | callee id => exact inStep_callee h mode stack
  | handle id key clause =>
    exact left rfl rfl (fun x _ down => by simpa [goesDown] using down)
      (fun sound => by simp_all [isSound]) rfl
  | replacement id =>
    exact left rfl rfl (fun x _ down => by simpa [goesDown] using down)
      (fun sound => by simp_all [isSound]) rfl
  | recover id selects next =>
    have reaches := reaches_of_good h mode stack rfl
    have ends (other : ∀ x, o = .leave x → x.target ≠ some id) := left (id := id)
      (kind := .recovery) rfl rfl
      (fun x same down => by simpa [goesDown, other x same] using down)
      (fun sound => by simp_all [isSound]) rfl
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show InStep (if to = some id then _ else _)
        split
        · exact inStep_recovered _ reaches
        · rename_i other
          exact ends (by rintro x same; obtain rfl := Out.leave.inj same; exact other)
      | _ => exact ends (by rintro x same; obtain rfl := Out.leave.inj same; simp [Exit.target])
    | _ => exact ends (by simp)
  | clause id =>
    have passes := passes_answered h mode stack
    cases o with
    | leave x => exact inStep_of_passes passes
    | _ => exact inStep_look passes
  | tryFinally id cleanup tail =>
    have reaches := reaches_of_good h mode stack rfl
    have opens : Opens { s with stack := k } id .plain o := opens_of_reaches reaches rfl rfl
    have sound : isSound (.inFinally id o tail :: k) = true := by
      have := reaches.sound
      have down := fun x same => reaches.down x same
      cases o <;> simp_all [isSound, goesDown]
    exact ⟨opens.mid (frame := .inFinally id o tail) rfl sound rfl [] rfl _, rfl⟩
  | inFinally id out tail => exact inStep_endFinally (reaches_of_good h mode stack rfl)

/-! ## Code runs -/

/-- An event with which code runs on. Only the layers may change. -/
theorem mid_event {s : State} {way way' : Way} {e : Event} {frame : Option Frame}
    {layer : Option Layer} (h : Mid s way [])
    (reads : (read s.trace).react e = { read s.trace with
      way := way', layers := layer.toList ++ (read s.trace).layers })
    (layers : layersOf (frame.toList ++ s.stack) =
      layer.toList.map Layer.plainly ++ layersOf s.stack)
    (sound : isSound (frame.toList ++ s.stack) = true)
    (numbers : numbersIn (frame.toList ++ s.stack) = numbersIn s.stack) (mode : Mode) :
    Mid { s.emit [e] with stack := frame.toList ++ s.stack, mode } way' [] := by
  have reads := (read_emit s [e]).trans reads
  refine ⟨reads ▸ ⟨rfl, ?_⟩, reads ▸ h.canceled, sound, ?_⟩
  · rw [List.map_append, h.at_.2, layers]
  · show Tracks (read (s.emit [e]).trace).errors _ _ ([] ++ numbersIn _)
    rw [reads, numbers]
    exact h.tracks

theorem run_eq {now : Now} (runs : now.way = .runs) : now.run = now := by
  obtain ⟨_, _, _, _, _⟩ := now
  dsimp only at runs
  subst runs
  rfl

theorem leaving_refuse {s : State} {x : Exit} {want : Frame → Bool} (h : Mid s .runs [])
    (blocks : ∀ f, want f = true → f.isBlock = true)
    (refused : seek want false none s.stack = .refused x) : Leaving (s.refuse x) x :=
  have ⟨closed, down⟩ := closedBy_of_refused blocks h.sound refused
  leaving_report h (by simp) closed down rfl

theorem mid_throw_running {s : State} (h : Mid s .runs []) (e : Err) (by_ : By)
    (inRun : by_.endsRun = false) (plain : isRefusal e by_ = false)
    (single : ∀ v ps, e = .cleanup v ps → by_ ≠ .library) :
    Mid (s.throw e by_) (.throws s.fresh e) [s.fresh] :=
  mid_throw h (by simp) inRun plain (.inl ⟨rfl, single⟩)

theorem inStep_start {s : State} (h : Mid s .runs []) (bare : isBare s.stack = true)
    (breaks : Option Err) (opens : Option (Id × (Val → Prog))) {by_ : By}
    (ends : by_.endsRun = true := by rfl) : InStep (s.start breaks opens by_) := by
  have run := run_eq h.at_.1
  unfold start
  split
  · exact leaving_refuse h nothing_isBlock (by assumption)
  · exact inStep_look_value h bare _ (.inl rfl)
  · rename_i e free _ _
    have mid : Mid (s.throw e by_) (.leaves (.defect s.fresh e)) [] := by
      have reads : read (s.throw e by_).trace =
          { read s.trace with way := .leaves (.defect s.fresh e) } := by
        rw [throw, read_emit]
        rcases By.either ends with rfl | rfl <;>
          simp [Now.react, Now.before, Now.next, run, Now.throw]
      exact ⟨reads ▸ ⟨rfl, h.at_.2⟩, reads ▸ h.canceled, h.sound, reads ▸ h.tracks.later⟩
    exact (leaving_of_mid mid (goesDown_of_isFree rfl h.sound free)).of
  · refine ⟨?_, bare⟩
    have mid (shielded : Bool) := mid_event (e := .began s.fresh opens.isSome shielded)
      (way' := .waits s.fresh) (frame := none) (layer := none) h
      (by simp [Now.react, Now.before, Now.next, run]) rfl h.sound rfl s.mode
    obtain ⟨a, b, c, d⟩ := mid (!isFree s.stack)
    exact ⟨a, b, c, d.later⟩

theorem inStep_unanswered {s : State} (h : Mid s .runs []) (bare : isBare s.stack = true) :
    InStep s.unanswered := by
  unfold unanswered
  split
  · exact inStep_start h bare _ none
  · exact mid_throw_running h _ _ (by simp) rfl (by simp)

theorem inStep_stop {s : State} (h : Mid s .runs []) (reason : Stop) : InStep (s.stop reason) := by
  have blocks : ∀ f : Frame, (match f with
      | .recover _ selects _ => decide (selects reason ≠ .passes)
      | _ => false) = true → f.isBlock = true := by
    intro f; cases f <;> simp [Frame.isBlock]
  have leaves {to : Option Id} (down : goesDown (.stop reason to) s.stack = true) :
      Leaving ((s.emit [.stopped reason to]).leave (.stop reason to)) (.stop reason to) :=
    (leaving_of_mid (mid_event (frame := none) (layer := none) h rfl rfl h.sound rfl s.mode)
      down).of
  unfold stop
  dsimp only
  split
  · exact leaving_refuse h blocks (by assumption)
  · rename_i id selects next found
    exact leaves (goesDown_of_sought blocks h.sound (.inr ⟨id, selects, next, rfl, found⟩))
  · rename_i nothing_
    exact leaves (goesDown_of_sought blocks h.sound (.inl ⟨rfl, nothing_⟩))
  · exact mid_throw_running h _ _ (by simp) rfl (by simp)

theorem inStep_ask {s : State} (h : Mid s .runs []) (bare : isBare s.stack = true) (key : Nat)
    (v : Val) : InStep (s.ask key v) := by
  unfold ask
  dsimp only
  split
  · refine leaving_refuse h ?_ (by assumption)
    intro f; cases f <;> simp [Frame.isBlock]
  · rename_i id key' clause _ _
    refine ⟨mid_event (frame := some (.clause id)) (layer := some (.clause id)) h ?_ rfl ?_ rfl _,
      rfl⟩
    · simp [Now.react, Now.before, Now.next, run_eq h.at_.1, h.at_.1]
    · simp [isSound, bare, h.sound]
  · exact inStep_unanswered h bare

/-- A request for the nearest scope. -/
theorem inStep_reserve {s : State} (h : Mid s .runs []) (bare : isBare s.stack = true)
    {next : Id → State} (goes : ∀ id, InStep (next id)) : InStep (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · refine leaving_refuse h ?_ (by assumption)
    intro f; cases f <;> simp [Frame.isBlock]
  · exact goes _
  · exact inStep_unanswered h bare

/-- A scope takes over a release. The reader's state does not change. -/
theorem mid_own {s : State} {way : Way} (h : Mid s way []) (scope resource : Id) {job : Job}
    (has : job.resource.isSome = true) (mode : Mode) :
    Mid { s.emit [.owned resource scope] with stack := own scope job s.stack, mode } way [] := by
  obtain ⟨layers, _, numbers, _⟩ := own_changes_nothing scope job s.stack
  have reads : read (s.emit [.owned resource scope]).trace = read s.trace := by rw [read_emit]; rfl
  refine ⟨reads ▸ ⟨h.at_.1, h.at_.2.trans layers.symm⟩, reads ▸ h.canceled,
    isSound_own scope has h.sound, ?_⟩
  show Tracks (read (s.emit [.owned resource scope]).trace).errors _ _ ([] ++ numbersIn _)
  rw [reads, numbers]
  exact h.tracks

theorem bare_own {s : State} (bare : isBare s.stack = true) (scope : Id) (job : Job) :
    isBare (own scope job s.stack) = true :=
  (own_changes_nothing scope job s.stack).2.2.2.1.trans bare

theorem inStep_finalize {s : State} (h : Mid s .runs []) (bare : isBare s.stack = true)
    (cleanup : Prog) (scope : Id) : InStep (s.finalize cleanup scope) := by
  obtain ⟨a, b, c, d⟩ := mid_own h scope s.fresh (job := ⟨s.fresh, cleanup⟩) rfl s.mode
  exact .inl ⟨⟨a, b, c, d.later⟩, bare_own bare _ _⟩

theorem inStep_begin {s : State} (h : Mid s .runs []) (bare : isBare s.stack = true)
    (breaks : Option Err) (p : Prog) : InStep (s.begin breaks p) := by
  have waits (f : Frame) (p : Prog) (f_ : (∃ next, f = .next next) ∨ ∃ next, f = .tryCatch next) :
      InStep (s.push f p) := by
    obtain ⟨at_, canceled, sound, tracks⟩ := h
    rcases f_ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨⟨at_, canceled, by simp [push, go, isSound, bare, sound], tracks⟩, rfl⟩
  cases p with
  | host => exact inStep_start h bare breaks none
  | acquire release => exact inStep_reserve h bare fun _ => inStep_start h bare breaks _
  | finalizer cleanup => exact inStep_reserve h bare fun _ => inStep_finalize h bare _ _
  | ret v => exact .inl ⟨h.of, bare⟩
  | code label =>
    refine .inl ⟨mid_event (frame := none) (layer := none) h ?_ rfl h.sound rfl _, bare⟩
    exact (run_eq h.at_.1).trans (by rw [← h.at_.1]; rfl)
  | raise e =>
    exact mid_throw_running h e .code (by simp) (by simp [isRefusal]) (by simp)
  | stop reason => exact inStep_stop h reason
  | ask key v => exact inStep_ask h bare key v
  | bind first next => exact waits _ _ (.inl ⟨_, rfl⟩)
  | tryCatch body next => exact waits _ _ (.inr ⟨_, rfl⟩)
  | «forever» body => exact waits _ _ (.inl ⟨_, rfl⟩)
  | call p =>
    refine inStep_enter h _ _ _ ?_ (by simp [isSound, h.sound]) rfl rfl
    have unmarked : markOf s.stack = [] := by
      revert bare
      cases s.stack with
      | nil => simp [markOf]
      | cons f k => cases f <;> simp [isBare, markOf]
    simp [layersOf, unmarked]
  | handle | recover | tryFinally | ensuring | «scoped» =>
    simp only [begin]
    refine inStep_enter h _ _ _ ?_ ?_ ?_ ?_ <;> first | rfl | simp [isSound, bare, h.sound]

/-! ## The host answers -/

theorem inStep_answer {s : State} {step : Id} {opens : Option (Id × (Val → Prog))}
    (h : Mid s (.waits step) []) (bare : isBare s.stack = true) (good : InStep s) (reply : Reply) :
    InStep (s.answer step opens reply) := by
  cases reply with
  | pending => exact good
  | ok v =>
    have mid : Mid (s.emit [.ended step (.ok v)]) .runs [] :=
      mid_event (frame := none) (layer := none) h rfl rfl h.sound rfl s.mode
    cases opens with
    | none => exact inStep_look_value mid bare v (.inl rfl)
    | some pair =>
      exact inStep_look_value (mid_own mid pair.1 step (job := ⟨step, pair.2 v⟩) rfl _)
        (bare_own bare _ _) v (.inl rfl)
  | fail e =>
    have mid : Mid (s.emit [.ended step (.fail e)]) (.fails e .host) [] :=
      mid_event (frame := none) (layer := none) h rfl rfl h.sound rfl s.mode
    have throws := mid_throw mid (e := e) (by_ := .host) (by simp) (by simp)
      (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩)
    unfold answer
    dsimp only
    split
    · rename_i aborted free
      split
      · exact inStep_look_value mid bare _ (.inr ⟨by simp [aborted], free, rfl⟩)
      · exact inStep_look_thrown throws
    · exact throws

theorem inStep_hear {s : State} (h : InStep s) (ready : ∀ p, s.mode ≠ .ready p)
    (cancel : Option Err) : InStep (s.hear cancel) := by
  obtain ⟨mode, stack, _⟩ := hear_same s cancel
  unfold InStep at h ⊢
  rw [mode, stack]
  split at h
  · exact absurd (by assumption) (ready _)
  · exact ⟨mid_hear h.1 cancel, h.2⟩
  · exact ⟨mid_hear h.1 cancel, h.2⟩
  · exact mid_hear h cancel
  · exact leaving_hear h cancel
  · rcases h with ⟨mid, bare⟩ | ⟨x, k, stack', sound, leaving⟩
    · exact .inl ⟨mid_hear mid cancel, bare⟩
    · refine .inr ⟨x, k, stack', sound, ?_⟩
      have heard := leaving_hear leaving cancel
      rw [hear_below] at heard
      exact heard.of
  · exact ⟨by rw [read_hear s cancel h.2.2]; exact h.1, h.2.1, by rw [read_hear s cancel h.2.2]⟩

theorem inStep_settle {s : State} {o : Out} (h : InStep s) (mode : s.mode = .out o)
    (stack : s.stack = []) : InStep (s.settle o) := by
  have ended : (read s.trace).reachEnd.layers = [] ∧ (read s.trace).canceled = s.aborted := by
    unfold InStep at h
    rw [mode] at h
    have ofMid {way : Way} {numbers : List Nat} (h : Mid s way numbers) :
        (read s.trace).reachEnd.layers = [] ∧ (read s.trace).canceled = s.aborted := by
      have none : (read s.trace).layers = [] := by simpa [stack, layersOf] using h.at_.2
      rw [reachEnd_of_open (by simp [none]) (.inr (by simp [none]))]
      exact ⟨none, h.canceled⟩
    cases o with
    | value v =>
      rcases h with ⟨mid, _⟩ | ⟨x, k, stack', _⟩
      · exact ofMid mid
      · simp [stack] at stack'
    | thrown no e => exact ofMid h
    | leave x => exact ⟨by simpa [stack, layersOf] using h.leaves.2, h.canceled⟩
  have reads (primary : Primary) : read (s.emit [.settled primary s.errors]).trace =
      (read s.trace).reachEnd := by rw [read_emit]; rfl
  exact ⟨(congrArg Now.layers (reads _)).trans ended.1, stack,
    (congrArg Now.canceled (reads _)).trans ((reachEnd_canceled _).trans ended.2)⟩

end State

/-! ## Every run -/

/-- One step of the machine keeps the invariant. -/
theorem inStep_step {s : State} (h : InStep s) (i : Input) : InStep (step i s) := by
  have heard := fun ready => State.inStep_hear h ready i.cancel
  obtain ⟨mode, stack, _⟩ := State.hear_same s i.cancel
  unfold step
  split
  · exact h
  · rename_i p ready
    obtain ⟨trace, empty, mid⟩ : s.trace = [] ∧ s.stack = [] ∧ Mid s .runs [] := by
      simpa [InStep, ready] using h
    split
    · exact State.inStep_look_value (State.mid_hear mid _) (by rw [stack, empty]; rfl) _ (.inl rfl)
    · exact ⟨State.mid_event (frame := none) (layer := none) mid (by rw [← mid.at_.1]; rfl) rfl
        mid.sound rfl _, by simp [State.emit, empty, isBare]⟩
  · rename_i p run
    have good := heard (by simp [run])
    rw [run] at mode
    simp only [InStep, mode] at good
    exact State.inStep_begin good.1 good.2 _ _
  · rename_i id opens wait
    have good := heard (by simp [wait])
    rw [wait] at mode
    have good' := good
    simp only [InStep, mode] at good'
    exact State.inStep_answer good'.1 good'.2 good _
  · rename_i o out
    have good := heard (by simp [out])
    rw [out] at mode
    dsimp only
    split
    · exact State.inStep_settle good mode (by assumption)
    · exact State.inStep_pass good mode (by assumption)

theorem inStep_run (p : Prog) (world : List Input) : InStep (run p world) := by
  have from_ : ∀ s, InStep s → InStep (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun s h => h
    | cons i rest ih => exact fun s h => ih _ (inStep_step h i)
  refine from_ _ ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_⟩
  constructor <;> simp [start, numbersIn]

/-- After any number of steps, what the reader computes from the trace is where the machine
stands: the same kind of thing is under way, in the same layers, with the same cancellation. -/
theorem reader_matches (p : Prog) (world : List Input) :
    Matches (read (run p world).trace) (run p world) := (inStep_run p world).matches

end Cringle.Tracked
