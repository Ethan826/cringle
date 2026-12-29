import OpenCode
/-! A stop that starts in cleanup of the library stays there, for the third part of C4.

The machine looks down its stack with `seek`. This file proves what each answer says about the
layers of the reader: whether cleanup of the library runs there, and whether a recovery lies
inside it. Nothing here depends on a claim. -/
namespace Cringle.Tracked

theorem isInCleanup_plainly (layers : List Layer) :
    isInCleanup (layers.map Layer.plainly) = isInCleanup layers := by
  unfold isInCleanup
  rw [List.any_map]
  congr 1
  funext layer
  cases layer <;> rfl

/-- The layers above a recovery. -/
def aboveRecovery (b : Id) (layers : List Layer) : List Layer :=
  layers.takeWhile (· ≠ .body b .recovery)

theorem aboveRecovery_plainly (b : Id) (layers : List Layer) :
    aboveRecovery b (layers.map Layer.plainly) = (aboveRecovery b layers).map Layer.plainly := by
  unfold aboveRecovery
  rw [List.takeWhile_map]
  congr 2
  funext layer
  cases layer <;> simp [Layer.plainly]

theorem isInCleanup_append (a b : List Layer) :
    isInCleanup (a ++ b) = (isInCleanup a || isInCleanup b) := List.any_append

/-- The layers that one frame adds. -/
def ownLayers (f : Frame) (k : Stack) : List Layer :=
  match f with
  | .callee id => .body id .generator :: markOf k
  | _ => layersOf [f]

theorem layersOf_cons (f : Frame) (k : Stack) :
    layersOf (f :: k) = ownLayers f k ++ layersOf k := by
  cases f <;> rfl

theorem ownLayers_quiet {f : Frame} (k : Stack) (cleans : f.isCleaning = false) :
    isInCleanup (ownLayers f k) = false := by
  cases f with
  | callee id => cases k with
    | nil => rfl
    | cons g k => cases g <;> rfl
  | cleaning => simp [Frame.isCleaning] at cleans
  | _ => rfl

theorem aboveRecovery_quiet {b : Id} {above below : List Layer}
    (quiet : isInCleanup above = false) (rest : isInCleanup (aboveRecovery b below) = false) :
    isInCleanup (aboveRecovery b (above ++ below)) = false := by
  induction above with
  | nil => exact rest
  | cons layer above ih =>
    have parts : isInCleanup [layer] = false ∧ isInCleanup above = false := by
      rw [← Bool.or_eq_false_iff, ← isInCleanup_append]; exact quiet
    unfold aboveRecovery at ih ⊢
    rw [List.cons_append, List.takeWhile_cons]
    split
    · exact (isInCleanup_append [layer] _).trans (by rw [parts.1, ih parts.2]; rfl)
    · rfl

/-- `seek` finds nothing, and says that it met no cleanup. -/
theorem not_inside_of_nothing {want : Frame → Bool} {hidden : Option Id} {k : Stack}
    (h : seek want false hidden k = .nothing false) : isInCleanup (layersOf k) = false := by
  induction k generalizing hidden with
  | nil => rfl
  | cons f k ih =>
    rcases seek_step h with ⟨_, _, no⟩ | ⟨_, h', below⟩ | ⟨_, cleans, ⟨_, no⟩ | ⟨h', below⟩⟩
    · simp at no
    · rcases seek_in_cleanup want h' k with ⟨_, h⟩ | h <;> simp [h] at below
    · simp at no
    · rw [layersOf_cons, isInCleanup_append, ownLayers_quiet k cleans, ih below]; rfl

/-- `seek` finds a recovery, and says that it met no cleanup before that. -/
theorem not_inside_of_found {want : Frame → Bool} {hidden : Option Id} {k : Stack} {id : Id}
    {selects : Stop → Pick} {next : Stop → Prog}
    (h : seek want false hidden k = .found (.recover id selects next) false) :
    isInCleanup (aboveRecovery id (layersOf k)) = false := by
  induction k generalizing hidden with
  | nil => simp [seek] at h
  | cons f k ih =>
    rcases seek_step h with ⟨_, _, no⟩ | ⟨_, h', below⟩ | ⟨_, cleans, ⟨_, here⟩ | ⟨h', below⟩⟩
    · simp at no
    · rcases seek_in_cleanup want h' k with ⟨_, h⟩ | h <;> simp [h] at below
    · obtain rfl : Frame.recover id selects next = f := by simpa using here
      simp [layersOf, aboveRecovery, isInCleanup]
    · rw [layersOf_cons]
      exact aboveRecovery_quiet (ownLayers_quiet k cleans) (ih below)

/-- `seek` says that it met cleanup, and the reader sees it too. -/
theorem inside_of_sought {want : Frame → Bool} {hidden : Option Id} {k : Stack}
    (sound : isSound k = true)
    (h : (∃ f, seek want false hidden k = .found f true) ∨
      seek want false hidden k = .nothing true) : isInCleanup (layersOf k) = true := by
  induction k generalizing hidden with
  | nil => simp [seek] at h
  | cons f k ih =>
    obtain ⟨result, seeks, ends⟩ : ∃ result, seek want false hidden (f :: k) = result ∧
        ((∃ f, result = .found f true) ∨ result = .nothing true) := ⟨_, rfl, h⟩
    rw [layersOf_cons, isInCleanup_append]
    rcases seek_step seeks with ⟨_, _, no⟩ | ⟨cleans, _⟩ | ⟨_, _, ⟨_, no⟩ | ⟨h', below⟩⟩
    · simp [no] at ends
    · cases f with
      | cleaning id kind =>
        have librarys : kind.isLibrarys = true := by simp_all [isSound]
        simp [ownLayers, layersOf, isInCleanup, librarys]
      | _ => simp [Frame.isCleaning] at cleans
    · simp [no] at ends
    · rw [ih (isSound_tail sound) (hidden := h') (by simpa [below] using ends), Bool.or_true]

/-- What `seek` finds is something that was wanted. -/
theorem wanted_of_found {want : Frame → Bool} {hidden : Option Id} {k : Stack} {f : Frame}
    (h : seek want false hidden k = .found f false) : want f = true := by
  induction k generalizing hidden with
  | nil => simp [seek] at h
  | cons g k ih =>
    rcases seek_step h with ⟨_, _, no⟩ | ⟨_, h', below⟩ | ⟨_, _, ⟨wants, here⟩ | ⟨h', below⟩⟩
    · simp at no
    · rcases seek_in_cleanup want h' k with ⟨_, h⟩ | h <;> simp [h] at below
    · obtain rfl : f = g := by simpa using here
      exact wants
    · exact ih below

/-- The reader is in cleanup exactly where the stack of the machine says so. -/
theorem Mid.isInCleanup {s : State} {way : Way} {numbers : List Nat} (h : Mid s way numbers) :
    isInCleanup (read s.trace).layers = isInCleanup (layersOf s.stack) := by
  rw [← isInCleanup_plainly, h.at_.2]

theorem Mid.aboveRecovery {s : State} {way : Way} {numbers : List Nat} (h : Mid s way numbers)
    (b : Id) : Tracked.isInCleanup (aboveRecovery b (read s.trace).layers) =
      Tracked.isInCleanup (Tracked.aboveRecovery b (layersOf s.stack)) := by
  rw [← h.at_.2, aboveRecovery_plainly, isInCleanup_plainly]

end Cringle.Tracked
