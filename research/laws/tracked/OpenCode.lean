import ReaderMatches
import OwnsAtOnce
/-! What is open and what is closed, on the stack and in the reader's layers.

C1b and C3 ask whether something closed lies between the code that runs and what it asks for. C1a,
C1b, C3, C4 and C5 ask whether the runner may look for a cancellation here. The machine answers from
its stack, with `seek` and `isFree`. The claims answer from the layers of the reader, with
`closedBy` and `canLook`. This file proves that the answers agree. It also defines `Distinct`, which
says that no two open blocks have the same number. BlockNumbers.lean proves that for every run.
Nothing here depends on a claim. -/
namespace Cringle.Tracked

/-! ## Checks that `follow` makes -/

/-- A check that does not look ahead holds after one more event if it held before, and the new
event passes it. -/
theorem follow_snoc (check : Now → Event → Now → Bool) (t : Trace) (e : Event) :
    follow (fun before e after _ => check before e after) (t ++ [e]) =
      (follow (fun before e after _ => check before e after) t &&
        check ((read t).before e) e ((read t).react e)) := by
  suffices ∀ now : Now, follow (fun before e after _ => check before e after) (t ++ [e]) now =
      (follow (fun before e after _ => check before e after) t now &&
        check ((t.foldl Now.react now).before e) e ((t.foldl Now.react now).react e)) from this {}
  induction t with
  | nil => simp [follow, Now.react]
  | cons first t ih =>
    intro now
    simp only [List.cons_append, follow, List.foldl_cons, Bool.and_assoc]
    rw [ih]
    rfl

/-- Two checks can be made together or one after the other. -/
theorem follow_and (check check' : Now → Event → Now → Trace → Bool) (t : Trace) (now : Now) :
    follow (fun before e after future =>
      check before e after future && check' before e after future) t now =
      (follow check t now && follow check' t now) := by
  induction t generalizing now with
  | nil => rfl
  | cons e t ih =>
    simp only [follow, ih]
    ac_rfl

/-- A stronger check implies a weaker one. -/
theorem follow_mono {check check' : Now → Event → Now → Trace → Bool} {t : Trace} {now : Now}
    (weaker : ∀ before e after future,
      check before e after future = true → check' before e after future = true)
    (h : follow check t now = true) : follow check' t now = true := by
  induction t generalizing now with
  | nil => rfl
  | cons e t ih =>
    simp only [follow, Bool.and_eq_true] at h ⊢
    exact ⟨weaker _ _ _ _ h.1, ih h.2⟩

/-! ## What a request can reach -/

/-- This layer is open here, and nothing closed lies above it. -/
def canReach (layer : Layer) (layers : List Layer) : Bool :=
  layers.contains layer && (closedBy (layers.takeWhile (· ≠ layer))).isNone

theorem mem_layersOf_cons {layer : Layer} {k : Stack} (f : Frame) (h : layer ∈ layersOf k) :
    layer ∈ layersOf (f :: k) := by
  cases f <;> simp [layersOf, h]

theorem closedBy_takeWhile (keep : Layer → Bool) {layers : List Layer}
    (h : closedBy layers = none) : closedBy (layers.takeWhile keep) = none := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    rw [List.takeWhile_cons]
    split
    · cases layer with
      | cleaning b kind out failed =>
        cases kind <;> cases out <;> simp_all [closedBy]
      | _ => simp_all [closedBy]
    · rfl

/-- What `seek` finds is on the stack, also from inside cleanup. -/
theorem mem_of_found {want : Frame → Bool} {f : Frame} {layer : Layer}
    (shows : ∀ k, ∃ rest, layersOf (f :: k) = layer :: rest) {k : Stack} {fromCleanup found : Bool}
    {hidden : Option Id} (h : seek want fromCleanup hidden k = .found f found) :
    layer ∈ layersOf k := by
  induction k generalizing hidden fromCleanup with
  | nil => simp [seek] at h
  | cons g k ih =>
    unfold seek at h
    split at h
    all_goals first
      | exact mem_layersOf_cons _ (ih h)
      | (split at h
         · first
           | exact mem_layersOf_cons _ (ih h)
           | (obtain ⟨rfl, _⟩ := Sought.found.inj h
              obtain ⟨rest, same⟩ := shows k
              simp [same])
         · first
           | exact mem_layersOf_cons _ (ih h)
           | simp at h)

theorem closedBy_cleaning {f : Frame} {k : Stack} (sound : isSound (f :: k) = true)
    (cleans : f.isCleaning = true) :
    ∃ top, layersOf (f :: k) = top :: layersOf k ∧ ∀ below, closedBy (top :: below) = none := by
  cases f with
  | cleaning id kind owed out errors =>
    refine ⟨_, rfl, fun below => ?_⟩
    cases kind <;> simp_all [isSound, Kind.isLibrarys, closedBy]
  | _ => simp [Frame.isCleaning] at cleans

/-- The converse of `closedBy_of_refused`. If `seek` refuses nothing and finds nothing, then no
exit closed the code. -/
theorem closedBy_of_nothing {want : Frame → Bool} {k : Stack} (sound : isSound k = true)
    {hidden : Option Id} {found : Bool} (h : seek want false hidden k = .nothing found) :
    closedBy (layersOf k) = none := by
  induction k generalizing hidden with
  | nil => rfl
  | cons f k ih =>
    rcases seek_step h with ⟨_, _, same⟩ | ⟨cleans, _⟩ | ⟨closes, cleans, stop⟩
    · simp at same
    · obtain ⟨top, layers, none⟩ := closedBy_cleaning sound cleans
      exact layers ▸ none _
    · rcases stop with ⟨_, impossible⟩ | ⟨_, below⟩
      · simp at impossible
      · exact (closedBy_cons k closes cleans).trans (ih (isSound_tail sound) below)

/-- A request for nothing finds nothing. -/
theorem nothing_found (fromCleanup found : Bool) (hidden : Option Id) (k : Stack) (f : Frame) :
    seek (fun _ => false) fromCleanup hidden k ≠ .found f found := by
  induction k generalizing fromCleanup hidden with
  | nil => simp [seek]
  | cons g k ih =>
    unfold seek
    split
    all_goals first | exact ih _ _ | (split <;> first | exact ih _ _ | simp_all)

/-- A layer stays in reach under a layer that closes nothing. -/
theorem canReach_cons {layer top : Layer} {rest : List Layer}
    (open_ : ∀ below, closedBy (top :: below) = closedBy below ∨ closedBy (top :: below) = none)
    (h : canReach layer rest = true) : canReach layer (top :: rest) = true := by
  simp only [canReach, Bool.and_eq_true, List.contains_cons, Bool.or_eq_true] at h ⊢
  refine ⟨.inr h.1, ?_⟩
  rw [List.takeWhile_cons]
  split
  · rcases open_ (rest.takeWhile (· ≠ layer)) with same | none
    · exact same ▸ h.2
    · rw [none]; rfl
  · rfl

theorem canReach_top (layer : Layer) (rest : List Layer) :
    canReach layer (layer :: rest) = true := by
  simp [canReach, closedBy]

/-- The converse for a request that finds its block. Nothing closed lies between the two. -/
theorem canReach_of_found {want : Frame → Bool} {f : Frame} {layer : Layer}
    (shows : ∀ k, ∃ rest, layersOf (f :: k) = layer :: rest) {k : Stack}
    (sound : isSound k = true) {hidden : Option Id} {found : Bool}
    (h : seek want false hidden k = .found f found) : canReach layer (layersOf k) = true := by
  induction k generalizing hidden with
  | nil => simp [seek] at h
  | cons g k ih =>
    rcases seek_step h with ⟨_, _, same⟩ | ⟨cleans, _, below⟩ | ⟨closes, cleans, stop⟩
    · simp at same
    · obtain ⟨top, layers, none⟩ := closedBy_cleaning sound cleans
      have mem := mem_of_found shows below
      rw [layers]
      simp only [canReach, List.contains_eq_mem, List.mem_cons, mem, or_true, decide_true,
        Bool.true_and]
      rw [List.takeWhile_cons]
      split
      · rw [none]; rfl
      · rfl
    · rcases stop with ⟨_, here⟩ | ⟨_, below⟩
      · obtain ⟨rfl, _⟩ := Sought.found.inj here
        obtain ⟨rest, same⟩ := shows k
        exact same ▸ canReach_top layer rest
      · have ih := ih (isSound_tail sound) below
        cases g with
        | inFinally id out tail =>
          cases out <;> first
            | simp [Frame.closes] at closes; done
            | exact canReach_cons (fun _ => .inl rfl) ih
        | callee id =>
          refine canReach_cons (fun _ => .inl rfl) ?_
          unfold markOf
          split
          · exact canReach_cons (fun _ => .inl rfl) ih
          · exact ih
        | closer | cleaning => simp [Frame.closes, Frame.isCleaning] at closes cleans
        | next | tryCatch | closedCallee => exact ih
        | _ => exact canReach_cons (fun _ => .inl rfl) ih

/-- What the reader leaves out makes no difference to what a request can reach. -/
theorem canReach_plainly (b : Id) (kind : Kind) (layers : List Layer) :
    canReach (.body b kind) (layers.map Layer.plainly) = canReach (.body b kind) layers := by
  have same (layer : Layer) : layer.plainly = .body b kind ↔ layer = .body b kind := by
    cases layer <;> simp [Layer.plainly]
  unfold canReach
  rw [List.takeWhile_map, closedBy_plainly]
  congr 1
  · rw [Bool.eq_iff_iff]
    simp [same]
  · congr 3
    funext layer
    simp [same]

/-! ## Where the runner looks -/

theorem canLook_plainly (layers : List Layer) :
    canLook (layers.map Layer.plainly) = canLook layers := by
  unfold canLook isInCleanup
  rw [List.any_map, List.all_map]
  congr 2
  · congr 1
    congr 1
    funext layer
    cases layer <;> rfl
  · congr 1
    funext layer
    cases layer with
    | cleaning b kind out => cases kind <;> cases out <;> rfl
    | _ => rfl

/-- The runner looks exactly where the claims let it: in no cleanup of the library, and in
nothing that is closed. -/
theorem canLook_layersOf {k : Stack} (sound : isSound k = true) :
    canLook (layersOf k) = isFree k := by
  have step (top : Layer) (rest : List Layer) :
      canLook (top :: rest) = (canLook [top] && canLook rest) := by
    simp only [canLook, isInCleanup, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      Bool.or_false, Bool.and_true, Bool.not_or]
    ac_rfl
  induction k with
  | nil => rfl
  | cons f k ih =>
    have ih := ih (isSound_tail sound)
    have free : isFree (f :: k) = (isFree [f] && isFree k) := by simp [isFree]
    rw [free, ← ih]
    cases f with
    | inFinally id out tail => rw [layersOf, step]; cases out <;> rfl
    | callee id =>
      rw [layersOf, step]
      unfold markOf
      split
      · rw [List.singleton_append, step]; rfl
      · rfl
    | cleaning id kind owed out errors =>
      rw [layersOf, step]
      cases kind <;> first | rfl | simp [isSound, Kind.isLibrarys] at sound
    | next | tryCatch | closedCallee => simp [layersOf, isFree]
    | _ => rw [layersOf, step]; rfl

/-! ## The end of a layer -/

/-- Closed code is on top, so no event may end a block here. -/
def isStuck (layers : List Layer) : Bool := layers.head? matches some (.closed _)

/-- If the stack has an open layer on top, so has the reader. -/
theorem not_isStuck {layers below : List Layer} {top : Layer}
    (h : layers.map Layer.plainly = top :: below) (open_ : isClosed top = false) :
    isStuck layers = false := by
  cases layers with
  | nil => simp at h
  | cons layer rest =>
    obtain ⟨rfl, _⟩ := List.cons.inj h
    cases layer <;> first | rfl | simp [Layer.plainly, isClosed] at open_

/-- After `reachEnd`, an exit has passed all the closed code on top. -/
theorem not_isStuck_of_leaves {now : Now} {x : Exit} {k : Stack} (h : LeavesAt now x k) :
    isStuck now.reachEnd.layers = false := by
  have top : ∀ layer, (now.reachEnd.layers.map Layer.plainly).head? = some layer →
      isClosed layer = false := by
    intro layer
    rw [h.2]
    intro same
    have := List.head?_dropWhile_not isClosed (layersOf k)
    rw [same] at this
    simpa using this
  cases layers : now.reachEnd.layers with
  | nil => rfl
  | cons layer rest => exact not_isStuck rfl (top _ (by rw [layers]; rfl))

/-! ## Numbers of blocks -/

/-- The number of the block that a frame stands for. A clause is no block: it has the number of
its handler. -/
def Frame.name : Frame → Option Id
  | .handle id .. | .recover id .. | .replacement id | .tryFinally id .. | .inFinally id ..
  | .callee id | .guard id .. | .cleaning id .. => some id
  | _ => none

/-- The numbers of the open blocks, innermost first. -/
def namesIn (k : Stack) : List Id := k.filterMap Frame.name

/-- No two open blocks have the same number, and each number was given out before. -/
structure Distinct (names : List Id) (fresh : Nat) : Prop where
  once : names.Nodup
  used : ∀ b ∈ names, b < fresh

theorem Distinct.mono {names less : List Id} {fresh later : Nat} (h : Distinct names fresh)
    (sub : less.Sublist names) (le : fresh ≤ later) : Distinct less later :=
  ⟨h.once.sublist sub, fun b m => Nat.lt_of_lt_of_le (h.used b (sub.subset m)) le⟩

/-- A block that opens gets a number of its own. -/
theorem Distinct.enter {names : List Id} {fresh : Nat} (h : Distinct names fresh) :
    Distinct (fresh :: names) (fresh + 1) := by
  refine ⟨List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (h.used _ m), h.once⟩, fun b m => ?_⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h.used _ m)

theorem namesIn_cons (f : Frame) (k : Stack) : namesIn (f :: k) = f.name.toList ++ namesIn k := by
  unfold namesIn
  rw [List.filterMap_cons]
  cases f.name <;> rfl

theorem namesIn_remember (x : Exit) (k : Stack) : namesIn (remember x k) = namesIn k := by
  induction k with
  | nil => rfl
  | cons f k ih => cases f <;> simp_all [remember, namesIn_cons, Frame.name]

theorem namesIn_own (scope : Id) (job : Job) (k : Stack) :
    namesIn (State.own scope job k) = namesIn k := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    unfold State.own at ih ⊢
    rw [List.map_cons, namesIn_cons, namesIn_cons, ih]
    cases f with
    | guard id kind => cases kind <;> rfl
    | _ => rfl

/-- The recovery that an exit goes to is still open. -/
theorem mem_of_goesDown {x : Exit} {b : Id} (target : x.target = some b) {k : Stack}
    (sound : isSound k = true) (down : goesDown x k = true) : b ∈ namesIn k := by
  induction k with
  | nil => simp [goesDown, target] at down
  | cons f k ih =>
    have ih := ih (isSound_tail sound)
    rw [namesIn_cons]
    refine List.mem_append.mpr ?_
    cases f with
    | recover id =>
      simp only [goesDown, target, Bool.or_eq_true, decide_eq_true_eq] at down
      rcases down with same | down
      · exact .inl (by simp_all [Frame.name])
      · exact .inr (ih down)
    | inFinally id out tail => cases out <;> exact .inr (ih (by simp_all [goesDown, isSound]))
    | cleaning => simp [goesDown] at down
    | _ => exact .inr (ih (by simp_all [goesDown, isSound]))

/-! ## The reader, in the middle of a step -/

theorem Mid.closedBy {s : State} {way : Way} {numbers : List Nat} (h : Mid s way numbers) :
    closedBy (read s.trace).layers = Tracked.closedBy (layersOf s.stack) := by
  rw [← closedBy_plainly, h.at_.2]

theorem Mid.canReach {s : State} {way : Way} {numbers : List Nat} (h : Mid s way numbers)
    (b : Id) (kind : Kind) :
    canReach (.body b kind) (read s.trace).layers =
      Tracked.canReach (.body b kind) (layersOf s.stack) := by
  rw [← canReach_plainly, h.at_.2]

theorem Mid.canLook {s : State} {way : Way} {numbers : List Nat} (h : Mid s way numbers) :
    canLook (read s.trace).layers = isFree s.stack := by
  rw [← canLook_plainly, h.at_.2, canLook_layersOf h.sound]

/-- A checkpoint records at most that the runner saw the cancellation. It does so only where the
runner looks, and never while an exit goes on. -/
theorem State.look_trace (s : State) (o : Out) : (s.look o).trace = s.trace ∨
    (s.look o).trace = s.trace ++ [.seen] ∧ s.aborted.isSome = true ∧
      isFree s.stack = true ∧ ∀ x, o ≠ .leave x := by
  unfold State.look
  split
  · exact .inr ⟨rfl, by simp [*]⟩
  · exact .inr ⟨rfl, by simp [*]⟩
  · exact .inl rfl

end Cringle.Tracked
