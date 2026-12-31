import Reading
import Step
/-! The stack of the machine, as the reader of a trace sees it.

`layersOf` turns the stack into the layers that the reader should have. The other functions say
what is true of every stack that a run can reach: where an exit goes, and which code stays
closed. All of them are checks that compute, so a search can test them. -/
namespace Cringle.Tracked

/-- The two sources of an error that ends the run. No `catch` of the program sees it. -/
@[simp] def By.endsRun : By → Bool
  | .runner | .unanswered => true
  | _ => false

theorem By.either {by_ : By} (ends : by_.endsRun = true) : by_ = .runner ∨ by_ = .unanswered := by
  cases by_ <;> simp_all

/-- The recovery that an exit goes to. Without one, it goes to the end of the run. -/
def Exit.target : Exit → Option Id
  | .stop _ to => to
  | _ => none

/-- The numbers of the errors that a cleanup keeps for its `CleanupError`. Only a block that
succeeded needs them. -/
def failedOf : Out → List (Nat × Err) → List Nat
  | .value _, errors => errors.map (·.1)
  | _, _ => []

/-- The mark that the reader puts under a generator whose caller stays closed. -/
def markOf : Stack → List Layer
  | .closedCallee x :: _ => [.closedCaller x]
  | _ => []

/-- The layers of a stack, innermost first. Code that waits for a value or an error leaves
nothing in a trace. A mark under a generator counts once, however often the machine set it. -/
def layersOf : Stack → List Layer
  | [] => []
  | .next _ :: k | .tryCatch _ :: k | .closedCallee _ :: k => layersOf k
  | .handle id .. :: k => .body id .handler :: layersOf k
  | .clause h :: k => .clause h :: layersOf k
  | .recover id .. :: k => .body id .recovery :: layersOf k
  | .replacement id :: k => .body id .replacement :: layersOf k
  | .tryFinally id .. :: k => .body id .plain :: layersOf k
  | .inFinally id out _ :: k => .cleaning id .plain out [] :: layersOf k
  | .callee id :: k => .body id .generator :: (markOf k ++ layersOf k)
  | .closer x :: k => .closed x :: layersOf k
  | .guard id kind _ :: k => .body id kind :: layersOf k
  | .cleaning id kind _ out errors :: k => .cleaning id kind out (failedOf out errors) :: layersOf k

/-- The reader also lists failed cleanup beside an error or an exit, and the machine does not.
Nothing reads that list, so it is left out here. -/
def Layer.plainly : Layer → Layer
  | .cleaning b kind out failed =>
    .cleaning b kind out (match out with | .value _ => failed | _ => [])
  | layer => layer

/-- This exit can go down the stack: it meets its recovery, or the end of the run, and before
that nothing that another exit closed. It never leaves cleanup of the library (rule 3). -/
def goesDown (x : Exit) : Stack → Bool
  | [] => x.target = none
  | .closer y :: _ | .inFinally _ (.leave y) _ :: _ => y = x
  | .closedCallee y :: k => y = x && goesDown x k
  | .cleaning .. :: _ => false
  | .recover id .. :: k => x.target = some id || goesDown x k
  | _ :: k => goesDown x k

/-- This exit closed all the code from here down to the nearest block of the library, and each
caller on the way has its mark. -/
def isShut (x : Exit) : Stack → Bool
  | .closer y :: _ => y = x
  | .callee _ :: .closedCallee y :: k => y = x && isShut x k
  | .closedCallee y :: k => y = x && isShut x k
  | .inFinally _ (.leave y) _ :: k => y = x && isShut x k
  | .next _ :: k | .tryCatch _ :: k | .tryFinally .. :: k | .inFinally .. :: k => isShut x k
  | _ => false

/-- No mark lies on top. The machine never runs code directly above a mark. -/
def isBare : Stack → Bool
  | .closedCallee _ :: _ => false
  | _ => true

/-- What every stack of a run satisfies. A scope owes releases, each with its resource.
`ensuring` owes its one cleanup, until it starts. An exit that a frame keeps can go on. -/
def isSound : Stack → Bool
  | [] => true
  | .callee _ :: k => isSound k
  | .closedCallee x :: k => isShut x k && isSound k
  | .closer x :: k | .inFinally _ (.leave x) _ :: k => isBare k && goesDown x k && isSound k
  | .guard _ .scope owed :: k => owed.all (·.resource.isSome) && isBare k && isSound k
  | .guard _ .ensuring [⟨none, _⟩] :: k => isBare k && isSound k
  | .guard .. :: _ => false
  | .cleaning _ kind owed out _ :: k =>
    kind.isLibrarys && owed.all (·.resource.isSome) && (kind = .scope || owed.isEmpty) &&
      (match out with | .leave x => goesDown x k | _ => true) && isBare k && isSound k
  | _ :: k => isBare k && isSound k

/-- The numbers of an error on its way. -/
def Out.numbers : Out → List Nat
  | .thrown no _ => [no]
  | _ => []

/-- The numbers of the errors that a stack still holds: those that go on after a cleanup, and
those that wait for a `CleanupError`. -/
def numbersIn : Stack → List Nat
  | [] => []
  | .inFinally _ out _ :: k => out.numbers ++ numbersIn k
  | .cleaning _ _ _ out errors :: k => failedOf out errors ++ out.numbers ++ numbersIn k
  | _ :: k => numbersIn k

/-- The exits that a stack still holds. -/
def exitsIn : Stack → List Exit
  | [] => []
  | .inFinally _ (.leave x) _ :: k | .cleaning _ _ _ (.leave x) _ :: k | .closer x :: k =>
    x :: exitsIn k
  | _ :: k => exitsIn k

/-! ## What the code can reach -/

/-- Handlers, recoveries and blocks. A request is for one of these. -/
def Frame.isBlock : Frame → Bool
  | .handle .. | .recover .. | .guard .. => true
  | _ => false

/-- The exit that closed the code above this frame. -/
def Frame.closes : Frame → Option Exit
  | .closer x | .inFinally _ (.leave x) _ => some x
  | _ => none

def Frame.isCleaning : Frame → Bool
  | .cleaning .. => true
  | _ => false

/-- One step of `seek`: it stops at this frame, or it goes on below. -/
theorem seek_step {want : Frame → Bool} {hidden : Option Id} {f : Frame} {k : Stack}
    {result : Sought} (h : seek want false hidden (f :: k) = result) :
    (∃ x, f.closes = some x ∧ result = .refused x) ∨
    (f.isCleaning = true ∧ ∃ hidden', seek want true hidden' k = result) ∨
    (f.closes = none ∧ f.isCleaning = false ∧
      ((want f = true ∧ result = .found f false) ∨
        ∃ hidden', seek want false hidden' k = result)) := by
  unfold seek at h
  split at h
  · exact .inr (.inl ⟨rfl, _, h⟩)
  · exact .inl ⟨_, rfl, by simpa using h.symm⟩
  · exact .inl ⟨_, rfl, by simpa using h.symm⟩
  · exact .inr (.inr ⟨rfl, rfl, .inr ⟨_, h⟩⟩)
  · exact .inr (.inr ⟨rfl, rfl, .inr ⟨_, h⟩⟩)
  all_goals
    rename_i cleaning finally_ closer _
    have closes : f.closes = none := by
      cases f with
      | closer x => exact absurd rfl (closer x)
      | inFinally id out tail =>
        cases out with
        | leave x => exact absurd rfl (finally_ id x tail)
        | _ => rfl
      | _ => rfl
    have cleans : f.isCleaning = false := by
      cases f with
      | cleaning => exact absurd rfl (cleaning _ _ _ _ _)
      | _ => rfl
    refine .inr (.inr ⟨closes, cleans, ?_⟩)
  · exact .inr ⟨_, h⟩
  · split at h
    · exact .inl ⟨by assumption, h.symm⟩
    · exact .inr ⟨_, h⟩

/-- From inside cleanup nothing is refused, and what is found is found from cleanup. -/
theorem seek_in_cleanup (want : Frame → Bool) (hidden : Option Id) (k : Stack) :
    (∃ f, seek want true hidden k = .found f true) ∨ seek want true hidden k = .nothing true := by
  induction k generalizing hidden with
  | nil => simp [seek]
  | cons f k ih =>
    unfold seek
    split
    all_goals first | exact ih _ | simpa using ih _ | skip
    split
    · exact .inl ⟨_, rfl⟩
    · exact ih _

/-- Code under a mark cannot ask for anything outside. -/
theorem seek_of_isShut {want : Frame → Bool} (blocks : ∀ f, want f = true → f.isBlock = true)
    {x : Exit} {k : Stack} (shut : isShut x k = true) (hidden : Option Id) :
    seek want false hidden k = .refused x := by
  have skips (f : Frame) (h : f.isBlock = false) : want f = false := by
    cases hw : want f with
    | false => rfl
    | true => simp [blocks f hw] at h
  induction k using isShut.induct <;> cases hidden <;>
    simp_all [isShut, seek, Frame.isBlock]

theorem goesDown_of_isShut {x : Exit} {k : Stack} (shut : isShut x k = true) :
    goesDown x k = true := by
  induction k using isShut.induct <;> simp_all [isShut, goesDown]

/-- The parts of a sound stack that hold for each frame. -/
theorem isSound_tail {f : Frame} {k : Stack} (sound : isSound (f :: k) = true) :
    isSound k = true := by
  unfold isSound at sound
  split at sound <;> simp_all

theorem goesDown_of_closes {f : Frame} {k : Stack} {x : Exit} (h : f.closes = some x) :
    goesDown x (f :: k) = true ∧ closedBy (layersOf (f :: k)) = some x := by
  cases f with
  | closer y => simp_all [Frame.closes, goesDown, layersOf, closedBy]
  | inFinally id out tail =>
    cases out <;> simp_all [Frame.closes, goesDown, layersOf, closedBy]
  | _ => simp [Frame.closes] at h

/-- An exit goes through every frame that neither closes nor cleans, but a mark has to agree. -/
theorem goesDown_cons {f : Frame} {k : Stack} {x : Exit} (closes : f.closes = none)
    (cleans : f.isCleaning = false) (marked : ∀ y, f = .closedCallee y → y = x)
    (down : goesDown x k = true) : goesDown x (f :: k) = true := by
  cases f with
  | inFinally id out tail => cases out <;> simp_all [Frame.closes, goesDown]
  | _ => simp_all [Frame.closes, Frame.isCleaning, goesDown]

theorem closedBy_cons {f : Frame} (k : Stack) (closes : f.closes = none)
    (cleans : f.isCleaning = false) : closedBy (layersOf (f :: k)) = closedBy (layersOf k) := by
  cases f with
  | inFinally id out tail => cases out <;> simp_all [Frame.closes, layersOf, closedBy]
  | callee id => cases k with
    | nil => rfl
    | cons g k => cases g <;> rfl
  | _ => simp_all [Frame.closes, Frame.isCleaning, layersOf, closedBy]

/-- The machine refuses a request only where the reader says that an exit closed the code, and
that exit can go down. -/
theorem closedBy_of_refused {want : Frame → Bool}
    (blocks : ∀ f, want f = true → f.isBlock = true) {x : Exit} {k : Stack}
    (sound : isSound k = true) {hidden : Option Id}
    (refused : seek want false hidden k = .refused x) :
    closedBy (layersOf k) = some x ∧ goesDown x k = true := by
  induction k generalizing hidden with
  | nil => simp [seek] at refused
  | cons f k ih =>
    rcases seek_step refused with ⟨y, closes, same⟩ | ⟨_, h', below⟩ | ⟨closes, cleans, stop⟩
    · obtain rfl : x = y := by simpa using same
      exact (goesDown_of_closes closes).symm
    · rcases seek_in_cleanup want h' k with ⟨_, h⟩ | h <;> simp [h] at below
    · rcases stop with ⟨_, impossible⟩ | ⟨h', below⟩
      · simp at impossible
      · have ⟨closed, down⟩ := ih (isSound_tail sound) below
        refine ⟨closedBy_cons k closes cleans ▸ closed, goesDown_cons closes cleans ?_ down⟩
        rintro y rfl
        have shut : isShut y k = true := by simp_all [isSound]
        simpa [seek_of_isShut blocks shut] using below

/-- A stop that finds a recovery can go down to it, and one that finds none can go to the end
of the run. -/
theorem goesDown_of_sought {want : Frame → Bool}
    (blocks : ∀ f, want f = true → f.isBlock = true) {reason : Stop} {to : Option Id}
    {k : Stack} (sound : isSound k = true) {hidden : Option Id}
    (sought : (to = none ∧ seek want false hidden k = .nothing false) ∨
      ∃ id selects next, to = some id ∧
        seek want false hidden k = .found (.recover id selects next) false) :
    goesDown (.stop reason to) k = true := by
  induction k generalizing hidden with
  | nil =>
    rcases sought with ⟨rfl, _⟩ | ⟨_, _, _, _, found⟩
    · simp [goesDown, Exit.target]
    · simp [seek] at found
  | cons f k ih =>
    obtain ⟨result, seeks, ends⟩ : ∃ result, seek want false hidden (f :: k) = result ∧
        ((to = none ∧ result = .nothing false) ∨ ∃ id selects next, to = some id ∧
          result = .found (.recover id selects next) false) := ⟨_, rfl, sought⟩
    rcases seek_step seeks with ⟨y, _, same⟩ | ⟨_, h', below⟩ | ⟨closes, cleans, stop⟩
    · simp [same] at ends
    · rcases seek_in_cleanup want h' k with ⟨_, h⟩ | h <;> simp [← below, h] at ends
    · rcases stop with ⟨_, here⟩ | ⟨h', below⟩
      · rcases ends with ⟨_, no⟩ | ⟨id, selects, next, rfl, yes⟩
        · simp [here] at no
        · obtain rfl : f = .recover id selects next := by simpa [here] using yes
          simp [goesDown, Exit.target]
      · refine goesDown_cons closes cleans ?_ (ih (isSound_tail sound) (hidden := h')
          (by simpa [below] using ends))
        rintro y rfl
        have shut : isShut y k = true := by simp_all [isSound]
        rw [seek_of_isShut blocks shut] at below
        simp [← below] at ends

/-- Closed code on top was closed by the exit that goes on. -/
theorem closed_of_goesDown {x y : Exit} {k : Stack} {rest : List Layer}
    (down : goesDown x k = true) (top : layersOf k = .closed y :: rest) : y = x := by
  induction k with
  | nil => simp [layersOf] at top
  | cons f k ih => cases f <;> simp_all [layersOf, goesDown]

/-- Where the runner looks, nothing is closed, so an exit can go to the end of the run. -/
theorem goesDown_of_isFree {x : Exit} (target : x.target = none) {k : Stack}
    (sound : isSound k = true) (free : isFree k = true) : goesDown x k = true := by
  have shutIsNotFree (y : Exit) (k : Stack) (shut : isShut y k = true) : isFree k = false := by
    induction k using isShut.induct <;> simp_all [isShut, isFree]
  induction k with
  | nil => simp [goesDown, target]
  | cons f k ih =>
    have parts : f.closes = none ∧ f.isCleaning = false ∧ isFree k = true := by
      cases f with
      | inFinally id out tail => cases out <;> simp_all [isFree, Frame.closes, Frame.isCleaning]
      | _ => simp_all [isFree, Frame.closes, Frame.isCleaning]
    refine goesDown_cons parts.1 parts.2.1 ?_ (ih (isSound_tail sound) parts.2.2)
    rintro y rfl
    have shut : isShut y k = true := by simp_all [isSound]
    simp [shutIsNotFree y k shut] at parts

def Layer.scope : Layer → Option Id
  | .body b .scope => some b
  | _ => none

theorem nearestScope_eq (layers : List Layer) :
    nearestScope layers = (visible none layers).findSome? Layer.scope := rfl

/-- The scope that the machine finds is the nearest one that the reader sees. -/
theorem visible_of_found {want : Frame → Bool}
    (scopes : ∀ f, want f = true ↔ ∃ id owed, f = .guard id .scope owed)
    {k : Stack} (sound : isSound k = true) {hidden : Option Id} {fromCleanup found : Bool}
    {f : Frame}
    (h : seek want fromCleanup hidden k = .found f found) :
    ∃ id owed, f = .guard id .scope owed ∧
      (visible hidden (layersOf k)).findSome? Layer.scope = some id := by
  have skips (f : Frame) (other : ∀ id owed, f ≠ .guard id .scope owed) : want f = false := by
    cases hw : want f with
    | false => rfl
    | true => obtain ⟨id, owed, same⟩ := (scopes f).mp hw; exact absurd same (other id owed)
  have takes (id : Id) (owed : List Job) : want (.guard id .scope owed) = true :=
    (scopes _).mpr ⟨id, owed, rfl⟩
  have marks (hidden : Option Id) (k : Stack) :
      (visible hidden (markOf k ++ layersOf k)).findSome? Layer.scope =
        (visible hidden (layersOf k)).findSome? Layer.scope := by
    unfold markOf
    split
    · cases hidden <;> simp [visible, List.findSome?_cons, Layer.scope]
    · rfl
  induction k generalizing hidden fromCleanup with
  | nil => simp [seek] at h
  | cons g k ih =>
    have ih := fun hidden fromCleanup => ih (isSound_tail sound) (hidden := hidden)
      (fromCleanup := fromCleanup)
    cases g with
    | guard id kind owed =>
      cases kind with
      | «scope» =>
        cases hidden with
        | none =>
          obtain ⟨rfl, _⟩ : Frame.guard id .scope owed = f ∧ _ := by simpa [seek, takes] using h
          exact ⟨id, owed, rfl, by simp [layersOf, visible, List.findSome?_cons, Layer.scope]⟩
        | some => simpa [layersOf, visible] using ih _ _ (by simpa [seek] using h)
      | «ensuring» =>
        cases hidden <;>
          simpa [layersOf, visible, List.findSome?_cons, Layer.scope] using
            ih _ _ (by simpa [seek, skips] using h)
      | _ => simp [isSound] at sound
    | inFinally id out tail =>
      cases out <;> cases hidden <;> cases fromCleanup <;>
        first
          | simp [seek] at h; done
          | simpa [layersOf, visible, List.findSome?_cons, Layer.scope] using
              ih _ _ (by simpa [seek, skips] using h)
    | closer x =>
      cases hidden <;> cases fromCleanup <;>
        first
          | simp [seek] at h; done
          | simpa [layersOf, visible, List.findSome?_cons, Layer.scope] using
              ih _ _ (by simpa [seek] using h)
    | _ =>
      cases hidden <;>
        simpa [layersOf, visible, List.findSome?_cons, Layer.scope, marks] using
          ih _ _ (by simpa [seek, skips] using h)

/-! ## What the reader leaves out -/

theorem closedBy_plainly (layers : List Layer) :
    closedBy (layers.map Layer.plainly) = closedBy layers := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
    cases layer with
    | cleaning b kind out failed =>
      cases kind <;> cases out <;> simp [closedBy, Layer.plainly, ih]
    | _ => simp [closedBy, Layer.plainly, ih]

theorem visible_plainly (hidden : Option Id) (layers : List Layer) :
    visible hidden (layers.map Layer.plainly) = (visible hidden layers).map Layer.plainly := by
  induction layers generalizing hidden with
  | nil => rfl
  | cons layer rest ih =>
    cases layer with
    | body b kind => cases kind <;> cases hidden <;> simp [visible, Layer.plainly, ih]
    | _ => cases hidden <;> simp [visible, Layer.plainly, ih]

theorem nearestScope_plainly (layers : List Layer) :
    nearestScope (layers.map Layer.plainly) = nearestScope layers := by
  rw [nearestScope_eq, nearestScope_eq, visible_plainly, List.findSome?_map]
  congr 1
  funext layer
  cases layer <;> rfl

/-- Closed layers on top, which the exit that closed them passes. -/
def isClosed : Layer → Bool
  | .closed _ => true
  | _ => false

theorem dropClosed_plainly (layers : List Layer) :
    (layers.dropWhile isClosed).map Layer.plainly =
      (layers.map Layer.plainly).dropWhile isClosed := by
  rw [List.dropWhile_map]
  congr 2
  funext layer
  cases layer <;> rfl

theorem closeCallers_plainly (x : Exit) (layers : List Layer) :
    (closeCallers x layers).map Layer.plainly = closeCallers x (layers.map Layer.plainly) := by
  induction layers using closeCallers.induct with
  | case6 layers closed called generator plain cleaning =>
    rw [closeCallers.eq_6 _ _ closed called generator plain cleaning]
    cases layers with
    | nil => rfl
    | cons layer rest =>
      cases layer with
      | body b kind => cases kind <;> simp_all [closeCallers, Layer.plainly]
      | cleaning b kind =>
        cases kind <;> first
          | exact absurd rfl (cleaning _ _ _ _)
          | simp [closeCallers, Layer.plainly]
      | _ => simp_all [closeCallers, Layer.plainly]
  | case3 b rest notMarked ih =>
    rw [closeCallers.eq_3 _ _ _ notMarked]
    simp only [List.map_cons, ih]
    rw [show (Layer.body b .generator).plainly = .body b .generator from rfl,
      closeCallers.eq_3 _ _ _ ?_]
    · rfl
    · intro y rest' same
      cases rest with
      | nil => simp at same
      | cons layer rest => cases layer <;> simp_all [Layer.plainly]
  | _ => simp_all [closeCallers, Layer.plainly]

/-! ## JavaScript replaces a close -/

theorem isBare_remember (x : Exit) {k : Stack} (bare : isBare k = true) :
    isBare (remember x k) = true := by
  cases k with
  | nil => rfl
  | cons f k => cases f <;> simp_all [remember, isBare]

theorem numbersIn_remember (x : Exit) (k : Stack) : numbersIn (remember x k) = numbersIn k := by
  induction k with
  | nil => rfl
  | cons f k ih => cases f <;> simp_all [remember, numbersIn]

theorem layersOf_head {k : Stack} {y : Exit} {rest : List Layer} :
    layersOf k ≠ .closedCaller y :: rest := by
  induction k with
  | nil => simp [layersOf]
  | cons f k ih => cases f <;> simp_all [layersOf]

/-- Where all callers have their mark, a second replaced close changes nothing. -/
theorem layersOf_remember_shut {x : Exit} {k : Stack} (shut : isShut x k = true) :
    layersOf (remember x k) = layersOf k := by
  induction k using isShut.induct <;> simp_all [isShut, remember, layersOf, markOf]

theorem isShut_remember {x : Exit} {k : Stack} (down : goesDown x k = true)
    (sound : isSound k = true) : isShut x (remember x k) = true := by
  induction k with
  | nil => simp [remember, isShut]
  | cons f k ih =>
    have ih := fun h => ih h (isSound_tail sound)
    cases f with
    | inFinally id out tail => cases out <;> simp_all [remember, isShut, goesDown, isSound]
    | _ => simp_all [remember, isShut, goesDown, isSound]

theorem isSound_remember {x : Exit} {k : Stack} (down : goesDown x k = true)
    (sound : isSound k = true) : isSound (remember x k) = true := by
  induction k with
  | nil => simp_all [remember, isSound, isBare]
  | cons f k ih =>
    have ih := fun h => ih h (isSound_tail sound)
    have shut := fun h => isShut_remember (k := k) (x := x) h (isSound_tail sound)
    have bare := isBare_remember x (k := k)
    cases f with
    | inFinally id out tail =>
      cases out <;> simp_all [remember, goesDown, isSound, goesDown_of_isShut]
    | guard | cleaning | closer => simp_all [remember, isSound, isBare]
    | _ => simp_all [remember, goesDown, isSound, isBare]

/-- The machine and the reader mark the same callers. -/
theorem layersOf_remember {x : Exit} {k : Stack} (down : goesDown x k = true)
    (sound : isSound k = true) : layersOf (remember x k) = closeCallers x (layersOf k) := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    have ih := fun h => ih h (isSound_tail sound)
    cases f with
    | callee id =>
      cases k with
      | nil => simp [remember, layersOf, markOf, closeCallers]
      | cons g k =>
        by_cases marked : ∃ y, g = .closedCallee y
        · obtain ⟨y, rfl⟩ := marked
          have shut : isShut x (.closedCallee y :: k) = true := by
            simp_all [isSound, goesDown, isShut]
          obtain ⟨rfl, below⟩ : y = x ∧ isShut x k = true := by simpa [isShut] using shut
          simp [remember, layersOf, markOf, closeCallers,
            layersOf_remember_shut below]
        · have bare : markOf (g :: k) = [] := by cases g <;> simp_all [markOf]
          have down : goesDown x (g :: k) = true := by simpa [goesDown] using down
          rw [layersOf, bare, List.nil_append, closeCallers.eq_3 _ _ _
            (fun _ _ => layersOf_head), ← ih down]
          simp [remember, layersOf, markOf]
    | inFinally id out tail =>
      cases out <;> simp_all [remember, goesDown, isSound, layersOf, closeCallers]
    | guard id kind => cases kind <;> simp_all [remember, isSound, layersOf, closeCallers]
    | cleaning id kind =>
      cases kind <;> simp_all [remember, isSound, layersOf, closeCallers, Kind.isLibrarys]
    | _ => simp_all [remember, goesDown, isSound, layersOf, closeCallers]

/-! ## A scope gets one more release -/

/-- `own` changes only what an open scope owes, so nothing else can tell. -/
theorem own_changes_nothing (scope : Id) (job : Job) (k : Stack) :
    layersOf (State.own scope job k) = layersOf k ∧
    markOf (State.own scope job k) = markOf k ∧
    numbersIn (State.own scope job k) = numbersIn k ∧
    isBare (State.own scope job k) = isBare k ∧
    (∀ x, isShut x (State.own scope job k) = isShut x k) ∧
    ∀ x, goesDown x (State.own scope job k) = goesDown x k := by
  induction k with
  | nil => simp [State.own]
  | cons f k ih =>
    obtain ⟨layers, mark, numbers, bare, shut, down⟩ := ih
    simp only [State.own] at layers mark numbers shut down
    cases f with
    | guard id kind owed =>
      cases kind <;>
        simp [State.own, layersOf, markOf, numbersIn, isBare, isShut, goesDown, *]
    | inFinally id out tail =>
      cases out <;>
        simp [State.own, layersOf, markOf, numbersIn, isBare, isShut, goesDown, *]
    | callee id =>
      refine ⟨by simp [State.own, layersOf, *], rfl, by simp [State.own, numbersIn, *], rfl, ?_,
        by simp [State.own, goesDown, *]⟩
      intro x
      cases k with
      | nil => rfl
      | cons g k =>
        have shut := shut x
        cases g with
        | closedCallee y => simpa [State.own, isShut] using shut
        | guard id kind => cases kind <;> rfl
        | _ => rfl
    | _ => simp [State.own, layersOf, markOf, numbersIn, isBare, isShut, goesDown, *]

theorem isSound_own (scope : Id) {job : Job} (resource : job.resource.isSome = true) {k : Stack}
    (sound : isSound k = true) : isSound (State.own scope job k) = true := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    have ih := ih (isSound_tail sound)
    obtain ⟨_, _, _, bare, shut, down⟩ := own_changes_nothing scope job k
    simp only [State.own] at ih bare shut down
    cases f with
    | guard id kind owed =>
      cases kind with
      | «scope» =>
        simp only [isSound, Bool.and_eq_true] at sound
        simp only [State.own, List.map_cons, isSound, bare, ih, sound, Bool.and_true]
        split <;> simp_all
      | «ensuring» =>
        match owed, sound with
        | [⟨none, _⟩], sound => simp_all [State.own, isSound]
      | _ => simp [isSound] at sound
    | inFinally id out tail => cases out <;> simp_all [State.own, isSound]
    | cleaning id kind owed out errors => cases out <;> simp_all [State.own, isSound]
    | _ => simp_all [State.own, isSound]

end Cringle.Tracked
