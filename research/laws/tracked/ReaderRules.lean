import ReaderStates
/-! The rules of the machine that end something keep the reader in step: errors, checkpoints,
the end of a block, of its cleanup and of a plain `finally`. ReaderMatches.lean puts them
together. -/
namespace Cringle.Tracked
namespace State

/-! ## Errors -/

/-- An error is thrown. It is no report of the library that closed code may not go on. If it is a
`CleanupError`, it stands for its parts from now on. -/
theorem mid_throw {s : State} {way : Way} {e : Err} {by_ : By} {parts : List Nat}
    (h : Mid s way parts) (runs : ∀ x, way ≠ .leaves x) (inRun : by_.endsRun = false)
    (plain : isRefusal e by_ = false)
    (parts_ : parts = [] ∧ (∀ v ps, e = .cleanup v ps → by_ ≠ .library) ∨
      by_ = .library ∧ ∃ v, e = .cleanup v parts) :
    Mid (s.throw e by_) (.throws s.fresh e) [s.fresh] := by
  have run : (read s.trace).run = { read s.trace with way := .runs } := by
    unfold Now.run
    split
    · exact absurd (h.at_.1.symm.trans (by assumption)) (runs _)
    · rfl
  have reads : read (s.throw e by_).trace = (read s.trace).run.throw s.fresh e by_ := by
    rw [throw, read_emit]; rfl
  rw [run] at reads
  rcases parts_ with ⟨rfl, notCleanup⟩ | ⟨rfl, v, rfl⟩
  · have reads : read (s.throw e by_).trace = { read s.trace with way := .throws s.fresh e } := by
      rw [reads]
      unfold Now.throw
      split <;> simp_all
    refine ⟨?_, ?_, h.sound, ?_⟩ <;> rw [reads]
    · exact ⟨rfl, h.at_.2⟩
    · exact h.canceled
    · exact h.tracks.raise
  · have reads : read (s.throw (.cleanup v parts) .library).trace =
        { read s.trace with
          way := .throws s.fresh (.cleanup v parts)
          errors := (read s.trace).errors.filter (!parts.contains ·.1) } := reads
    refine ⟨?_, ?_, h.sound, ?_⟩ <;> rw [reads]
    · exact ⟨rfl, h.at_.2⟩
    · exact h.canceled
    · exact (h.tracks.drop (by simp)).raise

/-- Errors that the machine alone notes: a `CleanupError` would stand for them. -/
theorem mid_notices {e : Err} {by_ : By} (es : List (Nat × Err)) {s : State}
    (h : Mid s (.fails e by_) (es.map (·.1))) : Mid (s.note es) (.fails e by_) [] := by
  suffices ∀ s, Mid s (.fails e by_) (es.map (·.1)) →
      Mid (es.foldl (fun s e => s.notice e.1) s) (.fails e by_) [] from (this s h).of
  clear h s
  induction es with
  | nil => exact fun s h => h
  | cons first es ih =>
    intro s h
    refine ih _ ?_
    have rest := h.tracks.mono (List.sublist_cons_self _ _)
    show Mid (s.notice first.1) _ _
    unfold notice
    split
    · exact ⟨h.at_, h.canceled, h.sound, rest⟩
    · have reads : read (emit { s with noticed := s.noticed ++ [first.1] }
          [.noticed first.1]).trace = read s.trace := by
        rw [read_emit]
        simp [Now.react, Now.before, Now.next, Now.notice, h.at_.1]
      refine ⟨?_, ?_, h.sound, ?_⟩ <;> rw [reads]
      · exact h.at_
      · exact h.canceled
      · have used := h.tracks.used first.1 (by simp)
        have new := (List.nodup_cons.mp h.tracks.once).1
        refine ⟨rest.once, rest.used, fun no m caught => ?_, fun no caught => ?_⟩
        · rcases List.mem_append.mp caught with caught | caught
          · exact rest.caught no m caught
          · obtain rfl : no = first.1 := by simpa using caught
            exact absurd m new
        · rcases List.mem_append.mp caught with caught | caught
          · exact rest.usedBefore no caught
          · obtain rfl : no = first.1 := by simpa using caught
            exact used

/-! ## Checkpoints -/

/-- The runner sees the cancellation, and an exit goes on. -/
theorem leaving_seen {s : State} {way : Way} {numbers : List Nat} {reason : Err} {x : Exit}
    (h : Mid s way numbers) (aborted : s.aborted = some reason) (free : isFree s.stack = true)
    (exit : match way with
      | .throws no e | .held no e =>
        numbers = [no] ∧ x = if isAbortOf e reason then .cancelled reason else .defect no e
      | _ => numbers = [] ∧ x = .cancelled reason) :
    Leaving ((s.emit [.seen]).leave x) x := by
  have canceled : (read s.trace).canceled = some reason := h.canceled.trans aborted
  have target : x.target = none := by
    split at exit <;> (obtain ⟨_, rfl⟩ := exit) <;> (try split) <;> rfl
  have down := goesDown_of_isFree target h.sound free
  suffices Mid (s.emit [.seen]) (.leaves x) [] from (leaving_of_mid this down).of
  have look : read (s.emit [.seen]).trace = (read s.trace).look := by rw [read_emit]; rfl
  refine ⟨?_, ?_, h.sound, ?_⟩ <;> rw [look] <;> unfold Now.look <;>
    rw [canceled, h.at_.1] <;> cases way <;> dsimp only at exit ⊢ <;>
    obtain ⟨rfl, rfl⟩ := exit
  all_goals first
    | exact ⟨rfl, h.at_.2⟩
    | exact aborted.symm
    | exact h.tracks
    | exact h.tracks.drop (keep := fun e => decide (e.1 ≠ _)) (by simp)

theorem inStep_look_value {s : State} {way : Way} (h : Mid s way []) (bare : isBare s.stack = true)
    (v : Val) (runs : way = .runs ∨ s.aborted.isSome = true ∧ isFree s.stack = true ∧
      way.error = none) : InStep (s.look (.value v)) := by
  unfold look
  split
  · rename_i reason aborted free _
    refine leaving_seen h aborted free ?_
    rcases runs with rfl | ⟨_, _, noError⟩
    · exact ⟨rfl, rfl⟩
    · cases way <;> simp_all [Way.error]
  · rename_i impossible; simp at impossible
  · rename_i no _
    rcases runs with rfl | ⟨some, free, _⟩
    · exact .inl ⟨h.of, bare⟩
    · obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp some
      exact absurd rfl (no reason v aborted free)

theorem inStep_look_thrown {s : State} {no : Nat} {e : Err} (h : Mid s (.throws no e) [no]) :
    InStep (s.look (.thrown no e)) := by
  unfold look
  split
  · rename_i impossible; simp at impossible
  · rename_i reason _ _ aborted free same
    obtain ⟨rfl, rfl⟩ := Out.thrown.inj same
    exact leaving_seen h aborted free ⟨rfl, rfl⟩
  · exact h.of

theorem inStep_look_leave {s : State} {x : Exit} (h : Leaving s x) :
    InStep (s.look (.leave x)) := by
  unfold look
  split
  · rename_i impossible; simp at impossible
  · rename_i impossible; simp at impossible
  · exact h.of

/-! ## The end of a block -/

/-- What the machine hands on after a block or a frame. -/
def Passes (s : State) : Out → Prop
  | .value _ => Mid s .runs [] ∧ isBare s.stack = true
  | .thrown no e => Mid s (.throws no e) [no]
  | .leave x => Leaving s x

theorem inStep_of_passes {s : State} {o : Out} (h : Passes s o) :
    InStep { s with mode := .out o } := by
  cases o with
  | value v => exact .inl ⟨h.1.of, h.2⟩
  | thrown no e => exact Mid.of h
  | leave x => exact Leaving.of h

theorem inStep_look {s : State} {o : Out} (h : Passes s o) : InStep (s.look o) := by
  cases o with
  | value v => exact inStep_look_value h.1 h.2 v (.inl rfl)
  | thrown no e => exact inStep_look_thrown h
  | leave x => exact inStep_look_leave h

/-- The only frames that a request looks for are blocks. -/
theorem nothing_isBlock : ∀ f : Frame, (fun _ => false) f = true → f.isBlock = true := by simp

theorem leaving_endEarly {s : State} {way : Way} {x : Exit} (h : Mid s way [])
    (runs : ∀ y, way ≠ .leaves y)
    (refused : seek (fun _ => false) false none s.stack = .refused x) :
    Leaving (s.endEarly x) x :=
  have ⟨closed, down⟩ := closedBy_of_refused nothing_isBlock h.sound refused
  leaving_report h runs closed down rfl

theorem inStep_endBlock {s : State} {out : Out} (h : Passes s out) : InStep (s.endBlock out) := by
  unfold endBlock
  split
  · exact leaving_endEarly h.1 (by simp) (by assumption)
  · rename_i no e refused
    obtain ⟨way, error, mid, _⟩ := mid_notice (numbers := []) h (.inl rfl)
    have mid : Mid (s.note [(no, e)]) way [] :=
      Mid.of ⟨mid.at_, mid.canceled, mid.sound, mid.tracks.mono (List.sublist_cons_self _ _)⟩
    refine leaving_endEarly mid (by rcases error with rfl | rfl <;> simp) ?_
    exact (congrArg _ (stack_notice s no)).trans refused
  · exact inStep_look h

/-- Errors of the cleanup after a success become one error. -/
theorem inStep_finish {s : State} {v : Val} {errors : List (Nat × Err)} (some : errors ≠ [])
    (h : Mid s (.fails (.cleanup v (errors.map (·.1))) .library) (errors.map (·.1)))
    (bare : isBare s.stack = true) : InStep (s.finish (.value v) errors) := by
  have stack_note : (s.note errors).stack = s.stack ∧ (s.note errors).aborted = s.aborted := by
    suffices ∀ s : State, (errors.foldl (fun s e => s.notice e.1) s).stack = s.stack ∧
        (errors.foldl (fun s e => s.notice e.1) s).aborted = s.aborted from this s
    clear h some
    induction errors with
    | nil => simp
    | cons e es ih =>
      intro s
      rw [List.foldl_cons, (ih _).1, (ih _).2, stack_notice, aborted_notice]
      exact ⟨rfl, rfl⟩
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil some
  unfold finish
  dsimp only
  split
  · rename_i canLook
    obtain ⟨aborted, free⟩ := Bool.and_eq_true_iff.mp canLook
    refine inStep_look_value (mid_notices _ h) (by rw [stack_note.1, bare]) v (.inr ⟨?_, ?_, rfl⟩)
    · rw [stack_note.2, aborted]
    · rw [stack_note.1, free]
  · exact inStep_endBlock (out := .thrown _ _) (mid_throw h (by simp) (by simp)
      (by simp [isRefusal]) (.inr ⟨rfl, v, rfl⟩))

/-! ## Cleanup of the library -/

/-- One layer of the stack is one layer of the reader. -/
theorem layers_cons {now : Now} {layer : Layer} {below : List Layer}
    (h : now.layers.map Layer.plainly = layer :: below) :
    ∃ top rest, now.layers = top :: rest ∧ top.plainly = layer ∧
      rest.map Layer.plainly = below := by
  simpa [List.map_eq_cons_iff] using h

theorem plainly_cleaning {top : Layer} {id : Id} {kind : Kind} {out : Out} {failed : List Nat}
    (h : top.plainly = .cleaning id kind out failed) :
    ∃ failed', top = .cleaning id kind out failed' ∧ ∀ v, out = .value v → failed' = failed := by
  cases top with
  | cleaning b kind' out' failed' =>
    cases out' <;> simp only [Layer.plainly, Layer.cleaning.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl, same⟩ := h <;> exact ⟨_, rfl, by simp [same]⟩
  | _ => simp [Layer.plainly] at h

/-- What goes on after the cleanup of a block. Its errors after a success become one. -/
def afterCleanup : Out → List Nat → Way
  | .value v, first :: more => .fails (.cleanup v (first :: more)) .library
  | out, _ => .after out

theorem leave_cleaned {now : Now} {id : Id} {kind : Kind} {out : Out} {failed : List Nat}
    {rest : List Layer} (layers : now.layers = .cleaning id kind out failed :: rest)
    (librarys : kind.isLibrarys = true) :
    now.leave .finished = { now with layers := rest, way := afterCleanup out failed } := by
  obtain ⟨way, _, _, _, _⟩ := now
  subst layers
  cases kind <;> simp [Kind.isLibrarys] at librarys <;> cases out <;> cases failed <;> rfl

/-- One piece of cleanup is over. The frame of the block is off the stack. -/
structure Cleaned (s : State) (frame : Frame) : Prop where
  at_ : At (read s.trace).reachEnd .runs (frame :: s.stack)
  canceled : (read s.trace).canceled = s.aborted
  sound : isSound (frame :: s.stack) = true
  tracks : Tracks (read s.trace).errors s.noticed s.fresh (numbersIn (frame :: s.stack))

/-- Where a block stands when its cleanup is over. Its errors after a success still have to become
one. -/
def Tidied (s : State) (out : Out) (errors : List (Nat × Err)) : Prop :=
  match out, errors with
  | .value v, _ :: _ => isBare s.stack = true ∧
      Mid s (.fails (.cleanup v (errors.map (·.1))) .library) (errors.map (·.1))
  | _, _ => Passes s out

theorem tidied {s : State} {id : Id} {kind : Kind} {out : Out} {errors : List (Nat × Err)}
    (h : Cleaned s (.cleaning id kind [] out errors)) :
    Tidied (s.emit [.left id kind .finished]) out errors := by
  have sound := h.sound
  simp only [isSound, Bool.and_eq_true] at sound
  obtain ⟨⟨⟨⟨⟨librarys, _⟩, _⟩, down⟩, bare⟩, sound⟩ := sound
  obtain ⟨top, rest, layers, plainly, below⟩ := layers_cons h.at_.2
  have left : read (s.emit [.left id kind .finished]).trace =
      (read s.trace).reachEnd.leave .finished := by rw [read_emit]; rfl
  have errors_ := reachEnd_errors (read s.trace)
  have canceled := (reachEnd_canceled (read s.trace)).trans h.canceled
  have tracks := h.tracks
  rw [← errors_] at tracks
  obtain ⟨failed, rfl, failed_⟩ := plainly_cleaning plainly
  rw [leave_cleaned layers librarys] at left
  cases out with
  | value v =>
    have failed_ : failed = errors.map (·.1) := failed_ v rfl
    subst failed_
    cases errors with
    | nil =>
      refine ⟨⟨?_, ?_, sound, ?_⟩, bare⟩ <;> rw [left]
      · exact ⟨rfl, below⟩
      · exact canceled
      · exact tracks
    | cons first more =>
      refine ⟨bare, ?_, ?_, sound, ?_⟩ <;> rw [left]
      · exact ⟨rfl, below⟩
      · exact canceled
      · simpa [emit, numbersIn, failedOf, Out.numbers] using tracks
  | thrown no e =>
    refine Mid.mk ?_ ?_ sound ?_ <;> rw [left]
    · exact ⟨rfl, below⟩
    · exact canceled
    · exact tracks
  | leave x =>
    refine leaving_of_mid ⟨?_, ?_, sound, ?_⟩ down <;> rw [left]
    · exact ⟨rfl, below⟩
    · exact canceled
    · exact tracks

theorem inStep_tidied {s : State} {out : Out} {errors : List (Nat × Err)}
    (h : Tidied s out errors) : InStep (s.finish out errors) := by
  cases out with
  | value v =>
    cases errors with
    | nil => exact inStep_endBlock (out := .value v) h
    | cons first more => exact inStep_finish (by simp) h.2 h.1
  | thrown no e => exact inStep_endBlock (out := .thrown no e) h
  | leave x => exact inStep_endBlock (out := .leave x) h

theorem inStep_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)} (h : Cleaned s (.cleaning id kind owed out errors)) :
    InStep (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil => exact inStep_tidied (tidied h)
  | cons job rest =>
    have librarys : kind.isLibrarys = true := by
      have := h.sound
      simp only [isSound, Bool.and_eq_true] at this
      exact this.1.1.1.1.1
    obtain ⟨resource, has⟩ := Option.isSome_iff_exists.mp
      (by have := h.sound; simp_all [isSound] : job.resource.isSome)
    have reads : read (s.emit (job.resource.toList.map (.release · id))).trace =
        { (read s.trace).reachEnd with way := .runs } := by rw [read_emit, has]; rfl
    refine ⟨Mid.mk ?_ ?_ ?_ ?_, rfl⟩
    · exact reads ▸ ⟨rfl, h.at_.2⟩
    · exact reads ▸ (reachEnd_canceled _).trans h.canceled
    · have := h.sound
      simp_all [push, go, emit, isSound]
    · exact reads ▸ (reachEnd_errors (read s.trace)).symm ▸ h.tracks

/-! ## A frame ends -/

/-- A block opens, and its body runs. -/
theorem inStep_enter {s : State} (h : Mid s .runs []) (kind : Kind)
    (frame : Id → Frame) (body : Prog)
    (layers : layersOf (frame s.fresh :: s.stack) = .body s.fresh kind :: layersOf s.stack)
    (sound : isSound (frame s.fresh :: s.stack) = true)
    (numbers : numbersIn (frame s.fresh :: s.stack) = numbersIn s.stack)
    (bareFrame : isBare [frame s.fresh] = true) : InStep (s.enter kind frame body) := by
  have reads : read ({ s with fresh := s.fresh + 1 }.emit [.enter s.fresh kind]).trace =
      { read s.trace with layers := .body s.fresh kind :: (read s.trace).layers } := by
    rw [read_emit]
    simp [Now.react, Now.before, Now.next, Now.run, h.at_.1]
  refine ⟨⟨?_, ?_, sound, ?_⟩, ?_⟩
  · exact reads ▸ ⟨h.at_.1, (congrArg (_ :: ·) h.at_.2).trans layers.symm⟩
  · exact reads ▸ h.canceled
  · refine reads ▸ ?_
    show Tracks _ _ _ ([] ++ numbersIn (frame s.fresh :: s.stack))
    rw [numbers]
    exact h.tracks.later
  · revert bareFrame
    simp only [enter, push, go]
    cases frame s.fresh <;> simp [isBare]

/-- The exit that goes on, if one does, can go down this stack. -/
def CanGo (o : Out) (k : Stack) : Prop := ∀ x, o = .leave x → goesDown x k = true

/-- An outcome has reached this frame, which is off the stack. The reader has no lag. -/
structure Reaches (s : State) (frame : Frame) (o : Out) : Prop where
  at_ : At (read s.trace).reachEnd (.after o) (frame :: s.stack)
  canceled : (read s.trace).canceled = s.aborted
  sound : isSound (frame :: s.stack) = true
  down : CanGo o (frame :: s.stack)
  tracks : Tracks (read s.trace).errors s.noticed s.fresh
    (o.numbers ++ numbersIn (frame :: s.stack))

/-- After an event that only takes the frame off, the outcome goes on. -/
theorem passes_of_reaches {s s' : State} {frame : Frame} {o : Out} (h : Reaches s frame o)
    (reads : read s'.trace =
      { (read s.trace).reachEnd with layers := (read s.trace).reachEnd.layers.tail })
    (layers : (layersOf (frame :: s.stack)).tail = layersOf s.stack)
    (down : CanGo o s.stack) (bare : isBare s.stack = true)
    (numbers : numbersIn (frame :: s.stack) = numbersIn s.stack)
    (stack : s'.stack = s.stack := by rfl) (aborted : s'.aborted = s.aborted := by rfl)
    (noticed : s'.noticed = s.noticed := by rfl) (fresh : s'.fresh = s.fresh := by rfl) :
    Passes s' o := by
  have sound := isSound_tail h.sound
  have at_ : At (read s'.trace) (.after o) s'.stack := by
    rw [reads, stack]
    exact ⟨h.at_.1, by rw [List.map_tail, h.at_.2, layers]⟩
  have canceled : (read s'.trace).canceled = s'.aborted := by
    rw [reads, aborted, ← h.canceled]
    exact reachEnd_canceled _
  have tracks : Tracks (read s'.trace).errors s'.noticed s'.fresh
      (o.numbers ++ numbersIn s'.stack) := by
    rw [reads, noticed, fresh, stack, ← numbers]
    exact (reachEnd_errors (read s.trace)).symm ▸ h.tracks
  have mid : Mid s' (.after o) o.numbers := ⟨at_, canceled, stack ▸ sound, tracks⟩
  cases o with
  | value v => exact ⟨mid, stack ▸ bare⟩
  | thrown no e => exact mid
  | leave x => exact leaving_of_mid mid (stack ▸ down x rfl)

/-- `left` takes one layer off, unless a caller below stays closed. -/
theorem leave_body {now : Now} {id : Id} {kind : Kind} {below : List Layer}
    (h : now.layers.map Layer.plainly = .body id kind :: below)
    (unmarked : ∀ x rest, below ≠ .closedCaller x :: rest) :
    now.leave .finished = { now with layers := now.layers.tail } := by
  obtain ⟨top, rest, layers, plainly, below_⟩ := layers_cons h
  obtain ⟨way, _, _, _, _⟩ := now
  dsimp only at layers
  subst layers
  cases top with
  | body b kind' =>
    unfold Now.leave
    dsimp only
    split
    · rename_i same
      simp only [List.cons.injEq] at same
      obtain ⟨_, rfl⟩ := same
      exact absurd below_.symm (unmarked _ _)
    all_goals first | rfl | simp_all
  | _ => simp [Layer.plainly] at plainly

/-- The end of a handler, a recovery, a replacement or a generator whose caller goes on. -/
theorem passes_left {s : State} {frame : Frame} {o : Out} {id : Id} {kind : Kind}
    (h : Reaches s frame o)
    (layers : layersOf (frame :: s.stack) = .body id kind :: layersOf s.stack)
    (down : CanGo o s.stack) (bare : isBare s.stack = true)
    (numbers : numbersIn (frame :: s.stack) = numbersIn s.stack) :
    Passes (s.emit [.left id kind .finished]) o := by
  refine passes_of_reaches h ?_ (by rw [layers]; rfl) down bare numbers
  rw [read_emit]
  exact leave_body (h.at_.2.trans layers) fun _ _ => layersOf_head

/-- The program of a recovery has closed. -/
theorem mid_closed {s : State} {id : Id} {selects : Stop → Pick} {next : Stop → Prog} {x : Exit}
    (h : Reaches s (.recover id selects next) (.leave x)) :
    Mid (s.emit [.closed id]) .runs [] := by
  have sound := h.sound
  simp only [isSound, Bool.and_eq_true] at sound
  have reads : read (s.emit [.closed id]).trace = { (read s.trace).reachEnd with
      way := .runs, layers := (read s.trace).reachEnd.layers.tail } := by rw [read_emit]; rfl
  refine ⟨?_, ?_, sound.2, ?_⟩ <;> rw [reads]
  · exact ⟨rfl, by rw [List.map_tail, h.at_.2]; rfl⟩
  · exact (reachEnd_canceled _).trans h.canceled
  · exact (reachEnd_errors (read s.trace)).symm ▸ h.tracks

theorem inStep_recovered {s : State} {id : Id} {selects : Stop → Pick} {next : Stop → Prog}
    {reason : Stop} {x : Exit} (pick : Pick) (h : Reaches s (.recover id selects next) (.leave x)) :
    InStep (s.recovered id reason pick next) := by
  have sound := h.sound
  simp only [isSound, Bool.and_eq_true] at sound
  have mid := mid_closed h
  unfold recovered
  dsimp only
  split
  · exact inStep_endBlock (out := .thrown _ _)
      (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩))
  · exact leaving_endEarly mid (by simp) (by assumption)
  · rename_i aborted free
    exact inStep_look_value mid sound.1 _ (.inl rfl)
  · refine inStep_enter mid _ _ _ rfl ?_ rfl rfl
    simpa [isSound, emit] using sound

theorem passes_of_mid {s : State} {o : Out} (h : Mid s (.after o) o.numbers)
    (down : CanGo o s.stack) (bare : isBare s.stack = true) : Passes s o := by
  cases o with
  | value v => exact ⟨h, bare⟩
  | thrown no e => exact h
  | leave x => exact leaving_of_mid h (down x rfl)

/-- The code of a plain `finally` is over. -/
theorem inStep_endFinally {s : State} {id : Id} {out result : Out} {tail : Tail}
    (h : Reaches s (.inFinally id out tail) result) :
    InStep (s.endFinally id out tail result) := by
  obtain ⟨top, rest, layers, plainly, below⟩ := layers_cons h.at_.2
  obtain ⟨failed, rfl, _⟩ := plainly_cleaning plainly
  have canceled := (reachEnd_canceled (read s.trace)).trans h.canceled
  have tracks := h.tracks
  rw [← reachEnd_errors (read s.trace)] at tracks
  have ways := h.at_.1
  have sound := isSound_tail h.sound
  have bare : isBare s.stack = true := by
    have := h.sound
    cases out <;> simp_all [isSound]
  have left (how : Ending) : read (s.emit [.left id .plain how]).trace =
      (read s.trace).reachEnd.leave how := by rw [read_emit]; rfl
  have downOut : CanGo out s.stack := by
    rintro x rfl
    have := h.sound
    simp_all [isSound]
  have downResult : CanGo result s.stack := by
    rintro x rfl
    have down := h.down x rfl
    cases out with
    | leave y =>
      obtain rfl : y = x := by simpa [goesDown] using down
      exact downOut y rfl
    | _ => simpa [goesDown] using down
  generalize (read s.trace).reachEnd = now at layers canceled tracks ways left
  obtain ⟨way, _, errors, _, seen⟩ := now
  dsimp only at layers canceled tracks ways
  subst layers ways canceled
  -- `finally` fell off its end, so what was on its way goes on.
  by_cases fell : (∃ v, result = .value v) ∧ tail = .falls
  · obtain ⟨⟨v, rfl⟩, rfl⟩ := fell
    exact inStep_of_passes (s := s.emit [.left id .plain .finished]) (passes_of_mid
      ⟨left _ ▸ ⟨rfl, below⟩, left _ ▸ rfl, sound, left _ ▸ tracks⟩ downOut bare)
  -- It ended in another way, and what was on its way is gone or closes the callers.
  suffices ∀ how, how ≠ .finished → ∀ kept,
      kept = (match out, result with
        | .leave _, .leave _ => s.stack
        | .leave x, _ => remember x s.stack
        | _, _ => s.stack) →
      InStep ((s.go kept (.out result)).emit [.left id .plain how]) by
    unfold endFinally
    cases result <;> cases tail <;> simp at fell <;>
      cases out <;> exact this _ (by simp) _ rfl
  rintro how early kept rfl
  refine inStep_of_passes (s := (s.go _ s.mode).emit [.left id .plain how]) ?_
  have leaves : ∀ x, out = .leave x → (∀ y, result ≠ .leave y) →
      Passes ((s.go (remember x s.stack) s.mode).emit [.left id .plain how]) result := by
    rintro x rfl other
    have down := downOut x rfl
    have reads : read (s.emit [.left id .plain how]).trace =
        ⟨.after result, closeCallers x rest, errors, s.aborted, seen⟩ := by
      rw [left]
      cases how <;> cases result <;> first | rfl | simp_all
    refine passes_of_mid ⟨reads ▸ ⟨rfl, ?_⟩, reads ▸ rfl, isSound_remember down sound,
      reads ▸ ?_⟩ ?_ (isBare_remember x bare)
    · rw [closeCallers_plainly, below]
      exact (layersOf_remember down sound).symm
    · simp only [emit, go, numbersIn_remember]
      exact tracks
    · rintro y rfl
      exact absurd rfl (other y)
  cases out with
  | value v =>
    have reads : read (s.emit [.left id .plain how]).trace =
        ⟨.after result, rest, errors, s.aborted, seen⟩ := by
      rw [left]; cases how <;> first | rfl | simp_all
    exact passes_of_mid ⟨reads ▸ ⟨rfl, below⟩, reads ▸ rfl, sound, reads ▸ tracks⟩ downResult bare
  | thrown no e =>
    have reads : read (s.emit [.left id .plain how]).trace =
        ⟨.after result, rest, errors.filter (·.1 ≠ no), s.aborted, seen⟩ := by
      rw [left]; cases how <;> first | rfl | simp_all
    refine passes_of_mid ⟨reads ▸ ⟨rfl, below⟩, reads ▸ rfl, sound, reads ▸ ?_⟩ downResult bare
    refine Tracks.drop (gone := [no]) (tracks.perm ?_) (by simp)
    simp only [numbersIn, Out.numbers, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | leave x =>
    cases result with
    | leave y =>
      have reads : read (s.emit [.left id .plain how]).trace =
          ⟨.leaves y, rest, errors, s.aborted, seen⟩ := by
        rw [left]; cases how <;> first | rfl | simp_all
      exact passes_of_mid ⟨reads ▸ ⟨rfl, below⟩, reads ▸ rfl, sound, reads ▸ tracks⟩ downResult
        bare
    | _ => exact leaves x rfl (by simp)

/-! ## An outcome goes through a frame -/

/-- The frames that the reader sees as they are when an outcome comes. Closed code and the
library's cleanup are the others: there the reader may lag. -/
def isPlainFrame : Frame → Bool
  | .next _ | .tryCatch _ | .closedCallee _ | .closer _ | .cleaning .. => false
  | _ => true

theorem reaches_of_good {s : State} {o : Out} {f : Frame} {k : Stack} (h : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = f :: k) (plain : isPlainFrame f = true) :
    Reaches { s with stack := k } f o := by
  obtain ⟨top, below, layers, open_, calm⟩ : ∃ top below, layersOf (f :: k) = top :: below ∧
      isClosed top = false ∧
      ∀ b kind out failed, top = .cleaning b kind out failed → kind.isLibrarys = false := by
    cases f <;> simp [isPlainFrame] at plain <;>
      exact ⟨_, _, rfl, rfl, by rintro _ _ _ _ same; cases same <;> rfl⟩
  have noLag (way : Way) (at_ : At (read s.trace) way s.stack) :
      (read s.trace).reachEnd = read s.trace := by
    obtain ⟨top', rest, layers', plainly, _⟩ := layers_cons (at_.2.trans (stack ▸ layers))
    refine reachEnd_of_open ?_ (.inr ?_)
    · rintro x rest' same
      obtain ⟨rfl, _⟩ := List.cons.inj (layers'.symm.trans same)
      simp [← plainly, Layer.plainly, isClosed] at open_
    · rintro b kind out failed rest' same
      obtain ⟨rfl, _⟩ := List.cons.inj (layers'.symm.trans same)
      exact calm b kind out _ plainly.symm
  have ofMid (h : Mid s (.after o) o.numbers) (down : CanGo o (f :: k)) :
      Reaches { s with stack := k } f o := by
    obtain ⟨at_, canceled, sound, tracks⟩ := h
    have lag := noLag _ at_
    rw [stack] at at_ sound tracks
    exact ⟨lag.symm ▸ at_, canceled, sound, down, tracks⟩
  unfold InStep at h
  rw [mode] at h
  cases o with
  | value v =>
    rcases h with ⟨mid, _⟩ | ⟨x, k', stack', _⟩
    · exact ofMid mid (by simp [CanGo])
    · obtain ⟨rfl, _⟩ := List.cons.inj (stack.symm.trans stack')
      simp [isPlainFrame] at plain
  | thrown no e => exact ofMid h (by simp [CanGo])
  | leave x =>
    obtain ⟨⟨way, layers'⟩, down, canceled, sound, tracks⟩ := h
    rw [stack] at layers' down sound tracks
    refine ⟨⟨way, ?_⟩, canceled, sound, fun y same => Out.leave.inj same ▸ down, tracks⟩
    rw [layers']
    show (layersOf (f :: k)).dropWhile isClosed = layersOf (f :: k)
    rw [layers, List.dropWhile_cons, open_]
    rfl

/-- What the reader knows when the cleanup of a block starts. -/
structure Opens (s : State) (id : Id) (kind : Kind) (o : Out) : Prop where
  way : (read s.trace).reachEnd.way.out (match why o with | .returned v => v | _ => 0) = o
  layers : (read s.trace).reachEnd.layers.map Layer.plainly = .body id kind :: layersOf s.stack
  canceled : (read s.trace).canceled = s.aborted
  tracks : Tracks (read s.trace).errors s.noticed s.fresh (o.numbers ++ numbersIn s.stack)

theorem Opens.mid {s : State} {id : Id} {kind : Kind} {o : Out} (h : Opens s id kind o)
    {frame : Frame}
    (layers : layersOf (frame :: s.stack) = .cleaning id kind o [] :: layersOf s.stack)
    (sound : isSound (frame :: s.stack) = true)
    (numbers : numbersIn (frame :: s.stack) = o.numbers ++ numbersIn s.stack) (more : Trace)
    (none : more = []) (mode : Mode) :
    Mid { (s.emit (.clean id kind (why o) :: more)) with stack := frame :: s.stack, mode }
      .runs [] := by
  subst none
  have reads : read (s.emit [.clean id kind (why o)]).trace =
      { (read s.trace).reachEnd with
        way := .runs
        layers := .cleaning id kind o [] :: (read s.trace).reachEnd.layers.tail } := by
    rw [read_emit]
    have way := h.way
    cases o <;> simp_all [Now.react, Now.before, Now.next, why]
  refine ⟨reads ▸ ⟨rfl, ?_⟩, ?_, sound, ?_⟩
  · rw [layers]
    simp only [List.map_cons, List.map_tail, h.layers, List.tail_cons]
    cases o <;> rfl
  · exact (congrArg Now.canceled reads).trans ((reachEnd_canceled _).trans h.canceled)
  · show Tracks (read (s.emit [.clean id kind (why o)]).trace).errors _ _ ([] ++ numbersIn _)
    rw [reads, numbers]
    exact (reachEnd_errors (read s.trace)).symm ▸ h.tracks

theorem opens_of_reaches {s : State} {f : Frame} {id : Id} {kind : Kind} {o : Out}
    (h : Reaches s f o) (layers : layersOf (f :: s.stack) = .body id kind :: layersOf s.stack)
    (numbers : numbersIn (f :: s.stack) = numbersIn s.stack) : Opens s id kind o :=
  ⟨by rw [h.at_.1]; cases o <;> rfl, h.at_.2.trans layers, h.canceled, numbers ▸ h.tracks⟩

/-! ## A cancellation arrives -/

theorem read_hear (s : State) (cancel : Option Err)
    (canceled : (read s.trace).canceled = s.aborted) :
    read (s.hear cancel).trace = { read s.trace with canceled := (s.hear cancel).aborted } := by
  unfold hear
  split
  · rename_i none
    rw [read_emit]
    simp [Now.react, Now.before, Now.next, canceled, none, emit]
  · rw [← canceled]

theorem hear_same (s : State) (cancel : Option Err) :
    (s.hear cancel).mode = s.mode ∧ (s.hear cancel).stack = s.stack ∧
      (s.hear cancel).noticed = s.noticed ∧ (s.hear cancel).fresh = s.fresh := by
  unfold hear
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem mid_hear {s : State} {way : Way} {numbers : List Nat} (h : Mid s way numbers)
    (cancel : Option Err) : Mid (s.hear cancel) way numbers := by
  obtain ⟨_, stack, noticed, fresh⟩ := hear_same s cancel
  have reads := read_hear s cancel h.canceled
  exact ⟨by rw [reads, stack]; exact h.at_, by rw [reads], stack ▸ h.sound,
    by rw [reads, stack, noticed, fresh]; exact h.tracks⟩

theorem leaving_hear {s : State} {x : Exit} (h : Leaving s x) (cancel : Option Err) :
    Leaving (s.hear cancel) x := by
  obtain ⟨_, stack, noticed, fresh⟩ := hear_same s cancel
  have reads := read_hear s cancel h.canceled
  have lag (now : Now) (c : Option Err) :
      { now with canceled := c }.reachEnd = { now.reachEnd with canceled := c } := by
    obtain ⟨way, layers, errors, _, _⟩ := now
    unfold Now.reachEnd Now.hasCaught
    cases way with
    | throws no e =>
      dsimp only
      generalize (!errors.any fun x => decide (x.1 = no)) = loose
      cases layers with
      | nil => rfl
      | cons layer rest =>
        cases layer <;> cases loose <;> first | rfl | (dsimp only; split <;> rfl)
    | held no e =>
      cases layers with
      | nil => rfl
      | cons layer rest => cases layer <;> first | rfl | (dsimp only; split <;> rfl)
    | _ =>
      cases layers with
      | nil => rfl
      | cons layer rest => cases layer <;> rfl
  refine ⟨?_, stack ▸ h.down, by rw [reads], stack ▸ h.sound,
    by rw [reads, stack, noticed, fresh]; exact h.tracks⟩
  rw [reads, stack, LeavesAt, lag]
  exact h.leaves

theorem hear_below (s : State) (k : Stack) (cancel : Option Err) :
    State.hear { s with stack := k } cancel = { s.hear cancel with stack := k } := by
  obtain ⟨_, _, _, aborted, _, _, _⟩ := s
  cases aborted <;> cases cancel <;> rfl

end State
end Cringle.Tracked
