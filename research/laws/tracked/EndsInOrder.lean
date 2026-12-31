import Owing
import LooksInTime
import CaughtErrors
import StopsInside
/-! The first three parts of C1a: a program closes from the inside out.

`Fine closesRight` says that every event so far passed the checks of these parts, whatever comes
later. Each rule of the machine keeps it. An event that ends a block, a cleanup or a clause names
the innermost layer of the reader, because the reader has the layers of the stack (`Reaches`,
`Opens`, `Cleaned`). Two events look ahead: the end of a block of the library in a closing
program, and the end of the program of a recovery. The machine records what has to follow in the
same step, so `Owes` holds that debt only inside a rule. -/
namespace Cringle.Tracked

/-- What `cleansInsideOut` asks at one event. -/
def isInnermost (before : Now) (e : Event) (future : Trace) : Bool :=
  match e, before.layers with
  | .clean b kind _, .body b' kind' :: _ => b = b' && kind = kind' && kind.cleans
  | .left b kind how, .body b' kind' :: _ =>
    b = b' && kind = kind' && !kind.cleans && how = .finished
  | .left b kind how, .cleaning b' kind' _ _ :: _ =>
    b = b' && kind = kind' && (how = .finished || kind = .plain)
  | .closed b, .body b' .recovery :: _ => b = b'
  | .answered h _, .clause h' :: _ => h = h'
  | .settled .., [] => future.isEmpty
  | .clean .., _ | .left .., _ | .closed _, _ | .answered .., _ | .settled .., _ => false
  | .seen, layers => canLook layers
  | _, _ => true

/-- The library says next that the `finally` ends here, perhaps after one other error. -/
def isEndReported (future : Trace) : Bool :=
  match (future.take 4).filter (!· matches .noticed _) with
  | .raised _ .endedEarly .library :: _
  | .raised .. :: .raised _ .endedEarly .library :: _ => true
  | _ => false

/-- What `endsAfterBlock` asks at one event. -/
def isEnding (e : Event) (after : Now) (future : Trace) : Bool :=
  match e with
  | .left _ .scope _ | .left _ .ensuring _ | .closed _ =>
    isEndReported future || (after.way matches .leaves _) || (closedBy after.layers).isNone
  | _ => true

/-- One of these follows the end of the program of a recovery. -/
def isReplaced (future : Trace) : Bool :=
  match future with
  | .enter _ .replacement :: _ | .raised _ _ .code :: _ | .raised _ .endedEarly .library :: _
  | .seen :: _ => true
  | _ => false

/-- The checks of the first three parts of C1a at one event. -/
def closesRight : Check := fun past e future =>
  isInnermost ((read past).before e) e future && isEnding e ((read past).react e) future &&
    (match e with | .closed _ => isReplaced future | _ => true)

theorem closesRight_iff (t : Trace) :
    (∀ past e future, t = past ++ e :: future → closesRight past e future = true) ↔
      cleansInsideOut t = true ∧ endsAfterBlock t = true ∧ replacesAfterClose t = true := by
  have first : cleansInsideOut t = true ↔ _ :=
    follow_iff (fun before e _ future => isInnermost before e future) t
  have second : endsAfterBlock t = true ↔ _ :=
    follow_iff (fun _ e after future => isEnding e after future) t
  have third : replacesAfterClose t = true ↔ _ :=
    atEach_iff (fun _ e future => match e with | .closed _ => isReplaced future | _ => true) t
  rw [first, second, third]
  simp only [closesRight, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun p e f s => (h p e f s).1.1, fun p e f s => (h p e f s).1.2,
    fun p e f s => (h p e f s).2⟩, fun h p e f s => ⟨⟨h.1 p e f s, h.2.1 p e f s⟩, h.2.2 p e f s⟩⟩

namespace State

/-- Nothing is wrong so far, and nothing has to follow. -/
def Orderly (s : State) : Prop := Fine closesRight s.trace

/-- An event that these parts say nothing about. -/
def isApart : Event → Bool
  | .clean .. | .left .. | .closed _ | .answered .. | .settled .. | .seen => false
  | _ => true

theorem closesRight_apart {e : Event} (apart : isApart e = true) (t future : Trace) :
    closesRight t e future = true := by
  cases e <;> first | (simp [isApart] at apart; done) | simp [closesRight, isInnermost, isEnding]

theorem orderly_apart {s : State} (h : Orderly s) (e : Event) (apart : isApart e = true := by rfl) :
    Orderly (s.emit [e]) := h.snoc fun _ => closesRight_apart apart _ _

/-! ## What follows the end of a block -/

/-- These later events are allowed if the library reports next that the `finally` ends here,
also if it catches an error before that. -/
def AllowsReport (may : Trace → Prop) : Prop := ∀ n more,
  may (.raised n .endedEarly .library :: more) ∧
    ∀ no, may (.noticed no :: .raised n .endedEarly .library :: more)

theorem allows_all : AllowsReport fun _ => True := fun _ _ => ⟨trivial, fun _ => trivial⟩

theorem orderly_notice {s : State} (h : Orderly s) (no : Nat) : Orderly (s.notice no) := by
  unfold notice
  split
  · exact h
  · exact orderly_apart (s := { s with noticed := _ }) h _

theorem orderly_note {s : State} (h : Orderly s) (es : List (Nat × Err)) :
    Orderly (s.note es) := by
  suffices ∀ s : State, Orderly s → Orderly (es.foldl (fun s e => s.notice e.1) s) from this s h
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun _ h => ih _ (orderly_notice h _)

theorem orderly_report {s : State} (h : Orderly s) (e : Err) (x : Exit) :
    Orderly ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) :=
  orderly_note (orderly_apart (s := { s with fresh := s.fresh + 1 }) h _) _

theorem orderly_endEarly {s : State} {may : Trace → Prop} (h : Owes closesRight s.trace may)
    (allows : ∀ n more, may (.raised n .endedEarly .library :: more)) (x : Exit) :
    Orderly (s.endEarly x) := by
  have raised : Orderly ({ s with fresh := s.fresh + 1 }.emit
      [.raised s.fresh .endedEarly .library]) :=
    Owes.snoc h (fun more _ => allows _ more) fun _ _ => closesRight_apart rfl _ _
  exact orderly_note raised [(s.fresh, .endedEarly)]

/-- The runner sees the cancellation only where it may look. -/
theorem orderly_look {s : State} {may : Trace → Prop} (h : Owes closesRight s.trace may)
    (looks : isFree s.stack = true → canLook (read s.trace).layers = true) (o : Out)
    (allows : (∀ more, may more) ∨ s.aborted.isSome = true ∧ isFree s.stack = true ∧
      (∀ x, o ≠ .leave x) ∧ ∀ more, may (.seen :: more)) :
    Orderly (s.look o) := by
  have seen (free : isFree s.stack = true) : Fine closesRight (s.trace ++ [.seen]) := by
    refine Owes.snoc h (fun more _ => ?_) fun _ _ => ?_
    · rcases allows with all | ⟨_, _, _, some⟩
      · exact all _
      · exact some _
    · simp [closesRight, isInnermost, isEnding, Now.before, looks free]
  unfold look
  split
  · exact seen (by assumption)
  · exact seen (by assumption)
  · rename_i o _ _ _ other other'
    rcases allows with all | ⟨aborted, free, stays, _⟩
    · exact h.weaken fun more _ => all more
    · obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp aborted
      cases o with
      | value v => exact absurd rfl (other _ v aborted free)
      | thrown no e => exact absurd rfl (other' _ no e aborted free)
      | leave x => exact absurd rfl (stays x)

theorem looks_of_passes {s : State} {o : Out} (h : Passes s o) (leaves : ∀ x, o ≠ .leave x) :
    isFree s.stack = true → canLook (read s.trace).layers = true := by
  intro free
  cases o with
  | value => rw [h.1.canLook, free]
  | thrown => rw [Mid.canLook h, free]
  | leave x => exact absurd rfl (leaves x)

theorem orderly_look_passes {s : State} {o : Out} (h : Orderly s) (passes : Passes s o) :
    Orderly (s.look o) := by
  cases o with
  | leave x => unfold look; split <;> first | exact h | contradiction
  | _ => exact orderly_look h (looks_of_passes passes (by simp)) _ (.inl fun _ => trivial)

/-- After a block of the library, the report follows, or nothing has to. -/
theorem orderly_endBlock {s : State} {out : Out} {may : Trace → Prop}
    (h : Owes closesRight s.trace may) (allows : AllowsReport may) (passes : Passes s out)
    (rests : (∃ x, out = .leave x) ∨ (∀ x, seek (fun _ => false) false none s.stack ≠ .refused x) →
      ∀ more, may more) : Orderly (s.endBlock out) := by
  unfold endBlock
  split
  · exact orderly_endEarly h (fun n more => (allows n more).1) _
  · rename_i no e _
    have noted : ∃ may', Owes closesRight (s.note [(no, e)]).trace may' ∧
        ∀ n more, may' (.raised n .endedEarly .library :: more) := by
      show ∃ may', Owes closesRight (s.notice no).trace may' ∧ _
      unfold notice
      split
      · exact ⟨may, h, fun n more => (allows n more).1⟩
      · exact ⟨fun more => may (.noticed no :: more), Owes.snoc h (fun _ allowed => allowed)
          fun _ _ => closesRight_apart rfl _ _, fun n more => (allows n more).2 no⟩
    obtain ⟨_, noted, allows⟩ := noted
    exact orderly_endEarly noted allows _
  · rename_i out _ _ value_ thrown_
    refine orderly_look_passes (h.weaken fun more _ => rests ?_ more) passes
    cases out with
    | value v => exact .inr fun x refused => value_ x v refused rfl
    | thrown no e => exact .inr fun x refused => thrown_ x no e refused rfl
    | leave x => exact .inl ⟨x, rfl⟩

/-! ## The end of a cleanup -/

/-- What may follow the end of a block of the library: the report, or anything if an exit goes on
or if none closed the code after the block. -/
def afterBlock (now : Now) (more : Trace) : Prop :=
  (isEndReported more || (now.way matches .leaves _) || (closedBy now.layers).isNone) = true

theorem afterBlock_open {now : Now} (open_ : closedBy now.layers = none) (more : Trace) :
    afterBlock now more := by simp [afterBlock, open_]

theorem allows_afterBlock (now : Now) : AllowsReport (afterBlock now) :=
  fun _ _ => ⟨rfl, fun _ => rfl⟩

/-- The same if an error was thrown first. -/
theorem allows_afterBlock_raised (now : Now) (n : Nat) (e : Err) (by_ : By) :
    AllowsReport fun more => afterBlock now (.raised n e by_ :: more) := by
  intro _ _
  cases e <;> cases by_ <;> exact ⟨rfl, fun _ => rfl⟩

/-- Where a request would not be refused, no exit closed the code. -/
theorem open_of_not_refused {k : Stack} (sound : isSound k = true)
    (goes : ∀ x, seek (fun _ => false) false none k ≠ .refused x) :
    closedBy (layersOf k) = none := by
  cases sought : seek (fun _ => false) false none k with
  | refused x => exact absurd sought (goes x)
  | nothing => exact closedBy_of_nothing sound sought
  | found f found => exact absurd sought (nothing_found _ _ _ _ _)

theorem orderly_finish {s : State} {out : Out} {errors : List (Nat × Err)}
    (h : Owes closesRight s.trace (afterBlock (read s.trace))) (tidied : Tidied s out errors)
    (caught : ∀ v, out = .value v → Caught s.noticed errors)
    (leaves : ∀ x, out = .leave x → (read s.trace).way = .leaves x) :
    Orderly (s.finish out errors) := by
  have open_ {way : Way} {numbers : List Nat} (mid : Mid s way numbers)
      (goes : ∀ x, seek (fun _ => false) false none s.stack ≠ .refused x) :
      ∀ more, afterBlock (read s.trace) more :=
    afterBlock_open (mid.closedBy.trans (open_of_not_refused mid.sound goes))
  unfold finish
  split
  · rename_i v first more
    obtain ⟨_, mid⟩ := tidied
    dsimp only
    split
    · rename_i seen
      simp only [Bool.and_eq_true] at seen
      obtain ⟨trace, stack, aborted⟩ := note_caught (caught v rfl)
      have rests := open_ mid fun x refused => by
        simp [not_free_of_refused refused] at seen
      refine orderly_look (may := afterBlock (read s.trace)) (by rw [trace]; exact h) ?_ _
        (.inl rests)
      rw [trace, stack, mid.canLook]
      exact id
    · refine orderly_endBlock (s := s.throw _ .library)
        (may := fun more => afterBlock (read s.trace) (.raised s.fresh _ .library :: more))
        (Owes.snoc h (fun _ allowed => allowed) fun _ _ => closesRight_apart rfl _ _)
        (allows_afterBlock_raised _ _ _ _)
        (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inr ⟨rfl, v, rfl⟩)) ?_
      rintro (⟨_, no⟩ | goes) more
      · cases no
      · exact open_ mid goes _
  · rename_i other
    have passes : Passes s out := by
      unfold Tidied at tidied
      split at tidied
      · exact absurd rfl (other _ _ _ rfl)
      · exact tidied
    refine orderly_endBlock h (allows_afterBlock _) passes ?_
    rintro (⟨x, rfl⟩ | goes) more
    · simp [afterBlock, leaves x rfl]
    · cases out with
      | value v => exact open_ passes.1 goes more
      | thrown no e => exact open_ (show Mid s _ _ from passes) goes more
      | leave x => simp [afterBlock, leaves x rfl]

theorem orderly_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)} (h : Orderly s)
    (cleaned : Cleaned s (.cleaning id kind owed out errors))
    (caught : ∀ v, out = .value v → Caught s.noticed errors) :
    Orderly (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    have librarys : kind.isLibrarys = true := by
      have := cleaned.sound
      simp only [isSound, Bool.and_eq_true] at this
      simp [this]
    obtain ⟨top, rest, layers, plainly, _⟩ := layers_cons cleaned.at_.2
    obtain ⟨failed, rfl, _⟩ := plainly_cleaning plainly
    have after : (read s.trace).react (.left id kind .finished) = _ :=
      leave_cleaned layers librarys
    refine orderly_finish (Owes.snoc h (fun _ _ => trivial) fun more allowed => ?_)
      (tidied cleaned) caught fun x value => ?_
    · rw [show read (s.emit _).trace = _ from read_snoc _ _] at allowed
      simp only [afterBlock] at allowed
      simp only [closesRight, isInnermost, Now.before, layers, isEnding, Bool.and_eq_true]
      cases kind <;> simp_all [Kind.isLibrarys]
    · show (read (s.trace ++ [_])).way = _
      rw [read_snoc, after, value]
      rfl
  | cons job rest =>
    show Orderly (s.emit (job.resource.toList.map (.release · id)))
    cases job.resource with
    | none => simpa [emit, Orderly] using h
    | some r => exact orderly_apart h (.release r id)

/-! ## One frame -/

theorem body_of_plainly {layer : Layer} {id : Id} {kind : Kind}
    (h : layer.plainly = .body id kind) : layer = .body id kind := by
  cases layer <;> simp_all [Layer.plainly]

/-- One of these events names the innermost layer: the end of a block without cleanup, of a plain
`finally` or of a clause, or the start of a cleanup. -/
theorem orderly_ends {s : State} {e : Event} {top : Layer} {below : List Layer} (h : Orderly s)
    (layers : (read s.trace).reachEnd.layers.map Layer.plainly = top :: below)
    (passes : match e, top with
      | .left b kind .finished, .body b' kind' => b = b' ∧ kind = kind' ∧ kind.cleans = false
      | .left b .plain _, .cleaning b' .plain _ _ => b = b'
      | .answered h _, .clause h' => h = h'
      | .clean b kind _, .body b' kind' => b = b' ∧ kind = kind' ∧ kind.cleans = true
      | _, _ => False) : Orderly (s.emit [e]) := by
  obtain ⟨layer, rest, layers, plainly, _⟩ := layers_cons layers
  refine h.snoc fun more => ?_
  have before : ((read s.trace).before e).layers = layer :: rest := by
    cases e <;> first | exact layers | cases top <;> exact passes.elim
  unfold closesRight isInnermost
  rw [before]
  split at passes
  · obtain ⟨rfl, rfl, plain⟩ := passes
    obtain rfl := body_of_plainly plainly
    rename_i kind _
    cases kind <;> simp_all [isEnding, Kind.cleans]
  · obtain ⟨_, rfl, _⟩ := plainly_cleaning plainly
    simp [passes, isEnding]
  · cases layer <;> simp_all [Layer.plainly, isEnding]
  · obtain ⟨rfl, rfl, cleans⟩ := passes
    obtain rfl := body_of_plainly plainly
    simp [cleans, isEnding]
  · exact passes.elim

/-- The program of a recovery has closed. What has to follow does. -/
theorem orderly_recovered {s : State} {id : Id} {selects : Stop → Pick} {next : Stop → Prog}
    {reason : Stop} (pick : Pick) (h : Orderly s)
    (reaches : Reaches s (.recover id selects next) (.leave (.stop reason (some id)))) :
    Orderly (s.recovered id reason pick next) := by
  have mid := mid_closed reaches
  obtain ⟨rest, layers, _⟩ := top_body (id := id) (kind := .recovery) reaches.at_.2
  have closed : Owes closesRight (s.emit [.closed id]).trace fun more =>
      afterBlock (read (s.emit [.closed id]).trace) more ∧ isReplaced more = true := by
    refine Owes.snoc h (fun _ _ => trivial) fun more allowed => ?_
    rw [show read (s.emit _).trace = _ from read_snoc _ _] at allowed
    simp only [afterBlock] at allowed
    simp [closesRight, isInnermost, isEnding, Now.before, layers, allowed]
  have open_ (goes : ∀ x, seek (fun _ => false) false none s.stack ≠ .refused x) :
      ∀ more, afterBlock (read (s.emit [.closed id]).trace) more :=
    afterBlock_open (mid.closedBy.trans (open_of_not_refused mid.sound goes))
  unfold recovered
  dsimp only
  split
  · rename_i e
    refine orderly_endBlock (s := (s.emit [.closed id]).throw e .code)
      (may := fun more => afterBlock _ (.raised _ e .code :: more))
      (Owes.snoc closed (fun _ allowed => ⟨allowed, rfl⟩) fun _ _ => closesRight_apart rfl _ _)
      (allows_afterBlock_raised _ _ _ _)
      (mid_throw mid (by simp) (by simp) (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩)) ?_
    rintro (⟨_, no⟩ | goes) more
    · cases no
    · exact open_ goes _
  · exact orderly_endEarly closed (fun n more => ⟨(allows_afterBlock _ n more).1, rfl⟩) _
  · rename_i aborted free _
    refine orderly_look closed (fun free => by rw [mid.canLook, free]) _
      (.inr ⟨by simp [aborted], free, by simp, fun more => ⟨open_ ?_ _, rfl⟩⟩)
    intro x refused
    have := not_free_of_refused refused
    simp_all [emit]
  · rename_i goes _
    exact Owes.snoc closed (fun more _ => ⟨open_ (fun x => goes x) _, rfl⟩)
      fun _ _ => closesRight_apart rfl _ _

theorem orderly_guard {s : State} {id : Id} {kind : Kind} {owed : List Job} {o : Out} {k : Stack}
    (inStep : InStep s) (h : Orderly s) (mode : s.mode = .out o)
    (stack : s.stack = .guard id kind owed :: k) :
    Orderly ({ s with stack := k }.pass o (.guard id kind owed)) := by
  have opens := opens_guard inStep mode stack
  have stack_ := stack_catchOut { s with stack := k } o
  have reaches := reaches_of_good inStep mode stack rfl
  have sound := reaches.sound
  have caught : Orderly (catchOut { s with stack := k } o) := by
    cases o with
    | thrown no e => exact orderly_notice (s := { s with stack := k }) h no
    | _ => exact h
  have cleans : Orderly ((catchOut { s with stack := k } o).emit [.clean id kind (why o)]) :=
    orderly_ends caught opens.layers ⟨rfl, rfl, by cases kind <;> simp_all [isSound, Kind.cleans]⟩
  suffices Orderly (((catchOut { s with stack := k } o).emit [.clean id kind (why o)]).tidy
    id kind owed o []) by cases o <;> exact this
  cases kind with
  | «scope» =>
    refine orderly_tidy cleans (cleaned_scope opens ?_) (by simp [Caught])
    rw [stack_]
    have down : ∀ x, o = .leave x → goesDown x k = true := fun x same => by
      simpa [goesDown] using reaches.down x same
    cases o <;> simp_all [isSound, Kind.isLibrarys]
  | «ensuring» =>
    match owed, sound with
    | [⟨none, cleanup⟩], _ =>
      unfold Orderly at cleans ⊢
      simpa [tidy, push, go, emit] using cleans
  | _ => simp [isSound] at sound

theorem orderly_cleaning {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (inStep : InStep s) (keeps : KeepsCaught s)
    (h : Orderly s) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k) :
    Orderly ({ s with stack := k }.pass o (.cleaning id kind owed out errors)) := by
  obtain ⟨s', errors', cleaned, same, _, caught, over⟩ := cleaned_piece_exactly inStep mode stack
  rw [same]
  refine orderly_tidy ?_ cleaned (caught fun v value e m => keeps e ?_)
  · cases o with
    | thrown no e =>
      cases out <;> obtain ⟨rfl, _⟩ := over <;>
        exact orderly_notice (s := { s with stack := k }) h no
    | _ => cases out <;> obtain ⟨rfl, _⟩ := over <;> exact h
  · subst value
    simp [keptIn, stack, Frame.kept, m]

theorem orderly_pass {s : State} {o : Out} {f : Frame} {k : Stack} (inStep : InStep s)
    (keeps : KeepsCaught s) (h : Orderly s) (mode : s.mode = .out o) (stack : s.stack = f :: k) :
    Orderly ({ s with stack := k }.pass o f) := by
  have h' : Orderly { s with stack := k } := h
  cases f with
  | guard id kind owed => exact orderly_guard inStep h mode stack
  | cleaning id kind owed out errors => exact orderly_cleaning inStep keeps h mode stack
  | tryCatch next =>
    cases o with
    | thrown no e => exact orderly_apart h' (.caught no)
    | _ => exact h'
  | closer x =>
    cases o with
    | thrown no e => exact orderly_note h' [(no, e)]
    | _ => exact h'
  | recover id selects next =>
    have reaches := reaches_of_good inStep mode stack rfl
    have left : Orderly (State.emit { s with stack := k } [.left id .recovery .finished]) :=
      orderly_ends h' reaches.at_.2 ⟨rfl, rfl, rfl⟩
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Orderly (if to = some id then _ else _)
        split
        · rename_i same
          subst same
          exact orderly_recovered _ h' reaches
        · exact left
      | _ => exact left
    | _ => exact left
  | clause id =>
    have reaches := reaches_of_good inStep mode stack rfl
    have answered : Orderly (State.emit { s with stack := k } [.answered id (why o)]) :=
      orderly_ends h' reaches.at_.2 rfl
    have passes := passes_answered inStep mode stack
    cases o with
    | leave x => exact answered
    | _ => exact orderly_look_passes answered passes
  | tryFinally id cleanup tail =>
    exact orderly_ends (e := .clean id .plain (why o)) h'
      (reaches_of_good inStep mode stack rfl).at_.2 ⟨rfl, rfl, rfl⟩
  | inFinally id out tail =>
    have reaches := reaches_of_good inStep mode stack rfl
    have ends (how : Ending) : Orderly (State.emit { s with stack := k } [.left id .plain how]) :=
      orderly_ends h' reaches.at_.2 (by cases how <;> rfl)
    show Orderly (State.endFinally _ id out tail o)
    unfold endFinally
    cases o <;> cases tail <;> exact ends _
  | handle id =>
    exact orderly_ends (e := .left id .handler .finished) h'
      (reaches_of_good inStep mode stack rfl).at_.2 ⟨rfl, rfl, rfl⟩
  | replacement id =>
    exact orderly_ends (e := .left id .replacement .finished) h'
      (reaches_of_good inStep mode stack rfl).at_.2 ⟨rfl, rfl, rfl⟩
  | callee id =>
    exact orderly_ends (e := .left id .generator .finished) h'
      (reaches_of_good inStep mode stack rfl).at_.2 ⟨rfl, rfl, rfl⟩
  | _ => cases o <;> exact h'

/-! ## Code runs, and the host answers -/

theorem orderly_start {s : State} (h : Orderly s) (mid : Mid s .runs []) (breaks : Option Err)
    (opens : Option (Id × (Val → Prog))) {by_ : By} :
    Orderly (s.start breaks opens by_) := by
  unfold start
  split
  · exact orderly_report h _ _
  · exact orderly_look h (fun free => by rw [mid.canLook, free]) _ (.inl fun _ => trivial)
  · exact orderly_apart h (.raised s.fresh _ by_)
  · exact orderly_apart h (.began s.fresh _ _)

theorem orderly_unanswered {s : State} (h : Orderly s) (mid : Mid s .runs []) :
    Orderly s.unanswered := by
  unfold unanswered
  split
  · exact orderly_start h mid _ none
  · exact orderly_apart h (.raised s.fresh _ .library)

theorem orderly_reserve {s : State} (h : Orderly s) (mid : Mid s .runs []) {next : Id → State}
    (goes : ∀ id, Orderly (next id)) : Orderly (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact orderly_report h _ _
  · exact goes _
  · exact orderly_unanswered h mid

theorem orderly_begin {s : State} (h : Orderly s) (mid : Mid s .runs []) (breaks : Option Err)
    (p : Prog) : Orderly (s.begin breaks p) := by
  cases p with
  | host => exact orderly_start h mid breaks none
  | acquire release => exact orderly_reserve h mid fun _ => orderly_start h mid breaks _
  | finalizer cleanup => exact orderly_reserve h mid fun id => orderly_apart h (.owned s.fresh id)
  | stop reason =>
    show Orderly (s.stop reason)
    unfold stop
    dsimp only
    split
    · exact orderly_report h _ _
    · exact orderly_apart h (.stopped ..)
    · exact orderly_apart h (.stopped ..)
    · exact orderly_apart h (.raised s.fresh _ .library)
  | ask key v =>
    show Orderly (s.ask key v)
    unfold ask
    dsimp only
    split
    · exact orderly_report h _ _
    · exact orderly_apart h (.asked _)
    · exact orderly_unanswered h mid
  | raise e => exact orderly_apart h (.raised s.fresh _ .code)
  | code label => exact orderly_apart h (.code label)
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    exact orderly_apart h (.enter s.fresh _)
  | _ => exact h

theorem orderly_answer {s : State} {step : Id} (h : Orderly s) (mid : Mid s (.waits step) [])
    (opens : Option (Id × (Val → Prog))) (reply : Reply) :
    Orderly (s.answer step opens reply) := by
  have ended : Orderly (s.emit [.ended step reply]) := orderly_apart h _
  have same (reply : Reply) : (read (s.emit [.ended step reply]).trace).layers =
      (read s.trace).layers := by
    rw [read_emit]
    cases reply <;> rfl
  have looks (free : isFree s.stack = true) : canLook (read s.trace).layers = true := by
    rw [mid.canLook, free]
  cases reply with
  | pending => exact h
  | ok v =>
    cases opens with
    | none => exact orderly_look ended (by rw [same]; exact looks) _ (.inl fun _ => trivial)
    | some pair =>
      refine orderly_look (s := { State.emit (s.emit [.ended step (.ok v)]) [.owned step pair.1]
        with stack := own pair.1 ⟨step, pair.2 v⟩ s.stack })
        (orderly_apart ended (.owned step pair.1)) ?_ _ (.inl fun _ => trivial)
      show isFree (own _ _ s.stack) = true →
        canLook (read (State.emit (s.emit _) _).trace).layers = true
      rw [read_emit]
      show _ → canLook (read (s.emit _).trace).layers = true
      rw [same, ← canLook_layersOf (isSound_own _ (by rfl) mid.sound),
        (own_changes_nothing _ _ _).1, canLook_layersOf mid.sound]
      exact looks
  | fail e =>
    unfold answer
    dsimp only
    split
    · split
      · exact orderly_look ended (by rw [same]; exact looks) _ (.inl fun _ => trivial)
      · refine orderly_look (s := (s.emit [.ended step (.fail e)]).throw e .host)
          (orderly_apart ended (.raised s.fresh e .host)) ?_ _ (.inl fun _ => trivial)
        have mid : Mid (s.emit [.ended step (.fail e)]) (.fails e .host) [] :=
          mid_event (frame := none) (layer := none) mid rfl rfl mid.sound rfl s.mode
        have throws := mid_throw mid (e := e) (by_ := .host) (by simp) (by simp)
          (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩)
        exact fun free => throws.canLook.trans free
    · exact orderly_apart ended (.raised s.fresh e .host)

theorem orderly_hear {s : State} (h : Orderly s) (cancel : Option Err) :
    Orderly (s.hear cancel) := by
  unfold hear
  split
  · exact orderly_apart h (.cancel _)
  · exact h

end State
end Cringle.Tracked
