import ClaimOfWorld
import ReaderMatches
import AfterCancel
/-! The proof of C0b, which ClaimOfWorld.lean states.

Most rules of the machine record only events of their own, and `State.Mute` says so. The rest are
few: `hear` records a cancellation, `answer` an answer, `start` the start of a step or a failure of
the runner, `unanswered` a request that nobody answers, and `settle` the end. `TraceAgrees` ties
the trace to the state between two steps. -/
namespace Cringle.Tracked

/-! ## Kinds of events -/

def isEnd (e : Event) : Bool := e matches .settled ..
def isBegan (e : Event) : Bool := e matches .began ..
/-- A step of the host starts outside the library's cleanup. -/
def isFreeStep (e : Event) : Bool := e matches .began _ _ false
def isWaiting : Way → Bool
  | .waits _ => true
  | _ => false
def isWait : Mode → Bool
  | .wait .. => true
  | _ => false

/-- Every event but a cancellation, an answer, the start of a step, a failure of the runner and the
end of the run. -/
def isMute : Event → Bool
  | .cancel _ | .ended .. | .began .. | .raised _ _ .runner | .settled .. => false
  | _ => true

/-- The error of a failure of the runner. -/
def failureOf : Event → Option Err
  | .raised _ e .runner => some e
  | _ => none

/-- The check of each single event after the news of a step (`told`). `RestFits` also counts the
failures of the runner. -/
def isAllowed (breaks : Option Err) : Event → Bool
  | .cancel _ | .ended .. => false
  | .began _ _ false => breaks.isNone
  | _ => true

/-- What `followsWorld` asks of the events after the news. -/
def RestFits (breaks : Option Err) (rest calm : Trace) : Prop :=
  rest.filterMap failureOf =
      (if calm.any isFreeStep = true then breaks.toList else calm.filterMap failureOf) ∧
    (calm.filterMap failureOf).all (· = .unhandled) = true ∧ rest.all (isAllowed breaks) = true

theorem mute_event {breaks : Option Err} {e : Event} (h : isMute e = true) :
    isFreeStep e = false ∧ failureOf e = none ∧ isAllowed breaks e = true ∧ isEnd e = false ∧
      isBegan e = false := by
  cases e with
  | raised no e by_ =>
    cases by_ <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact Bool.noConfusion h
  | _ => first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | exact Bool.noConfusion h

theorem fine_mute {breaks : Option Err} {more : Trace} (h : more.all isMute = true) :
    RestFits breaks more more ∧ more.any isEnd = false ∧ more.any isBegan = false := by
  induction more with
  | nil => exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  | cons e es ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨failures, unhandled, allowed⟩, ends, begins⟩ := ih h.2
    obtain ⟨free, failure, fits, end_, began⟩ := mute_event (breaks := breaks) h.1
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.filterMap_cons_none failure, List.any_cons, free, Bool.false_or]; exact failures
    · rw [List.filterMap_cons_none failure]; exact unhandled
    · rw [List.all_cons, fits, allowed]; rfl
    · rw [List.any_cons, end_, ends]; rfl
    · rw [List.any_cons, began, begins]; rfl

/-! ## Rules that record only mute events -/

namespace State

/-- From `s` to `s'` the trace grows by mute events only, and the run does not end. -/
structure Mute (s s' : State) : Prop where
  grows : ∃ more, s'.trace = s.trace ++ more ∧ more.all isMute = true
  goes : s'.mode = .settled → s.mode = .settled

theorem Mute.none {s s' : State} (trace : s'.trace = s.trace := by rfl)
    (goes : s'.mode = .settled → s.mode = .settled := by
      first
        | exact id
        | exact fun h => Mode.noConfusion h
        | (intro h; simp only [State.emit] at h; exact h)) : Mute s s' :=
  ⟨⟨[], by simp [trace], rfl⟩, goes⟩

theorem Mute.one {s s' : State} (e : Event) (trace : s'.trace = s.trace ++ [e] := by rfl)
    (mute : isMute e = true := by rfl)
    (goes : s'.mode = .settled → s.mode = .settled := by
      first
        | exact id
        | exact fun h => Mode.noConfusion h
        | (intro h; simp only [State.emit] at h; exact h)) : Mute s s' :=
  ⟨⟨[e], trace, by simp [mute]⟩, goes⟩

theorem Mute.trans {a b c : State} (h : Mute a b) (h' : Mute b c) : Mute a c := by
  obtain ⟨⟨m, trace, mute⟩, goes⟩ := h
  obtain ⟨⟨m', trace', mute'⟩, goes'⟩ := h'
  exact ⟨⟨m ++ m', by rw [trace', trace, List.append_assoc],
    by rw [List.all_append, mute, mute']; rfl⟩, goes ∘ goes'⟩

theorem mute_notice (s : State) (no : Nat) : Mute s (s.notice no) := by
  unfold notice
  split
  · exact .none
  · exact .one (.noticed no)

theorem mute_note (s : State) (es : List (Nat × Err)) : Mute s (s.note es) := by
  suffices ∀ s : State, Mute s (es.foldl (fun s e => s.notice e.1) s) from
    (this s).trans .none
  induction es with
  | nil => exact fun _ => .none
  | cons e es ih => exact fun s => (mute_notice s _).trans (ih _)

/-- Any throw but that of the runner. -/
theorem mute_throw (s : State) (e : Err) {by_ : By} (other : by_ ≠ .runner) :
    Mute s (s.throw e by_) :=
  .one (.raised s.fresh e by_) rfl (by cases by_ <;> first | rfl | exact absurd rfl other)

theorem mute_report (s : State) (e : Err) (x : Exit) :
    Mute s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) :=
  (Mute.one (s' := { s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library])
    (.raised s.fresh e .library)).trans ((mute_note _ _).trans .none)

theorem mute_look (s : State) (o : Out) : Mute s (s.look o) := by
  unfold look
  split
  · exact .one .seen
  · exact .one .seen
  · exact .none

theorem mute_endBlock (s : State) (out : Out) : Mute s (s.endBlock out) := by
  unfold endBlock
  split
  · exact mute_report s _ _
  · exact (mute_note s _).trans (mute_report _ _ _)
  · exact mute_look s _

theorem mute_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    Mute s (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (mute_note s _).trans (mute_look _ _)
    · exact (mute_throw s _ (by simp)).trans (mute_endBlock _ _)
  · exact mute_endBlock s _

theorem mute_tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) : Mute s (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    exact (Mute.one (s' := s.emit [.left id kind .finished]) (.left id kind .finished)).trans
      (mute_finish _ _ _)
  | cons job rest =>
    exact ⟨⟨job.resource.toList.map (.release · id), rfl,
      by cases job.resource <;> rfl⟩, fun h => Mode.noConfusion h⟩

theorem mute_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    Mute s (s.endFinally id out tail result) := by
  unfold endFinally
  cases result <;> cases tail <;> exact .one (.left id .plain _)

theorem mute_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) : Mute s (s.recovered id reason pick next) := by
  refine Mute.trans (b := s.emit [.closed id]) (.one (.closed id)) ?_
  unfold recovered
  dsimp only
  split
  · exact (mute_throw _ _ (by simp)).trans (mute_endBlock _ _)
  · exact mute_report _ _ _
  · exact mute_look _ _
  · exact .one (.enter _ .replacement)

theorem mute_pass (s : State) (o : Out) (f : Frame) : Mute s (s.pass o f) := by
  cases f with
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Mute s (if to = some id then _ else _)
        split
        · exact mute_recovered s id reason _ next
        · exact .one (.left id .recovery .finished)
      | _ => exact .one (.left id .recovery .finished)
    | _ => exact .one (.left id .recovery .finished)
  | clause id =>
    have answered (why : Why) : Mute s (s.emit [.answered id why]) := .one (.answered id why)
    cases o with
    | leave x => exact .one (.answered id _)
    | _ => exact (answered _).trans (mute_look _ _)
  | tryFinally id cleanup tail => exact .one (.clean id .plain _)
  | inFinally id out tail => exact mute_endFinally s id out tail o
  | closer x => cases o <;> first | exact .none | exact (mute_note s _).trans .none
  | guard id kind owed =>
    have cleans (s : State) : Mute s (s.emit [.clean id kind (why o)]) := .one (.clean id kind _)
    cases o with
    | thrown no e => exact (mute_notice s no).trans ((cleans _).trans (mute_tidy _ _ _ _ _ _))
    | _ => exact (cleans s).trans (mute_tidy _ _ _ _ _ _)
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact (mute_notice s no).trans (mute_tidy _ _ _ _ _ _)
      | _ => exact (mute_note s _).trans (mute_tidy _ _ _ _ _ _)
    | _ => cases out <;> exact mute_tidy _ _ _ _ _ _
  | tryCatch next =>
    cases o with
    | thrown no e => exact .one (.caught no)
    | _ => exact .none
  | handle id => exact .one (.left id .handler .finished)
  | replacement id => exact .one (.left id .replacement .finished)
  | callee id => exact .one (.left id .generator .finished)
  | _ => cases o <;> exact .none

/-- The events after an answer. -/
theorem mute_answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog))) {reply : Reply}
    (came : reply ≠ .pending) :
    Mute (s.emit [.ended step reply]) (s.answer step opens reply) := by
  cases reply with
  | pending => exact absurd rfl came
  | ok v =>
    cases opens with
    | none => exact mute_look _ _
    | some pair =>
      exact Mute.trans (b := State.emit { s.emit [.ended step (.ok v)] with
        stack := own pair.1 ⟨step, pair.2 v⟩ s.stack } [.owned step pair.1])
        (.one (.owned step pair.1)) (mute_look _ _)
  | fail e =>
    unfold answer
    dsimp only
    split
    · split
      · exact mute_look _ _
      · exact (mute_throw _ _ (by simp)).trans (mute_look _ _)
    · exact mute_throw _ _ (by simp)

/-! ## The first piece of a program -/

/-- What a rule does with each failure of the runner, or with none. It is mute, or a step of the
host starts outside the library's cleanup unless the runner fails, or one starts inside it, or
nobody answers a request outside that cleanup. -/
def Outcome (s : State) (rule : Option Err → State) : Prop :=
  (∃ s', Mute s s' ∧ ∀ breaks, rule breaks = s') ∨
  ((∃ no opens, (rule none).trace = s.trace ++ [.began no opens false]) ∧
    isWait (rule none).mode = true ∧
    ∀ e, (∃ no, (rule (some e)).trace = s.trace ++ [.raised no e .runner]) ∧
      (rule (some e)).mode ≠ .settled) ∨
  (∃ s', (∃ no opens, s'.trace = s.trace ++ [.began no opens true]) ∧ isWait s'.mode = true ∧
    ∀ breaks, rule breaks = s') ∨
  ∃ s', (∃ no, s'.trace = s.trace ++ [.raised no .unhandled .runner]) ∧ s'.mode ≠ .settled ∧
    ∀ breaks, rule breaks = s'

theorem start_cases (s : State) (opens : Option (Id × (Val → Prog))) :
    Outcome s fun breaks => s.start breaks opens := by
  obtain ⟨mode, stack, fresh, aborted, errors, noticed, trace⟩ := s
  unfold Outcome start
  dsimp only
  generalize seek (fun _ => false) false none stack = sought
  generalize isFree stack = free
  cases sought with
  | refused x => exact .inl ⟨_, mute_report _ .refused x, fun _ => rfl⟩
  | _ =>
    cases free with
    | false =>
      exact .inr (.inr (.inl ⟨State.emit ⟨.wait fresh opens, stack, fresh + 1, aborted, errors,
        noticed, trace⟩ [.began fresh opens.isSome true], ⟨fresh, opens.isSome, rfl⟩, rfl,
        fun breaks => by cases aborted <;> cases breaks <;> rfl⟩))
    | true =>
      cases aborted with
      | some reason =>
        exact .inl ⟨_, mute_look _ (.value 0), fun breaks => by cases breaks <;> rfl⟩
      | none =>
        exact .inr (.inl ⟨⟨fresh, opens.isSome, rfl⟩, rfl,
          fun e => ⟨⟨fresh, rfl⟩, fun h => Mode.noConfusion h⟩⟩)

theorem unanswered_cases (s : State) : Outcome s fun _ => s.unanswered := by
  cases free : isFree s.stack with
  | false =>
    rw [unanswered_inside free]
    exact .inl ⟨_, mute_throw s .unhandled (by_ := .library) (by simp), fun _ => rfl⟩
  | true =>
    rw [unanswered_free free]
    have starts := start_cases s none
    unfold Outcome at starts
    dsimp only at starts
    rcases starts with ⟨s', mute, same⟩ | ⟨_, _, fails⟩ | ⟨s', began, waits, same⟩ |
      ⟨s', raised, open_, same⟩
    · exact .inl ⟨s', mute, fun _ => same _⟩
    · obtain ⟨raised, open_⟩ := fails .unhandled
      exact .inr (.inr (.inr ⟨_, raised, open_, fun _ => rfl⟩))
    · exact .inr (.inr (.inl ⟨s', began, waits, fun _ => same _⟩))
    · exact .inr (.inr (.inr ⟨s', raised, open_, fun _ => same _⟩))

theorem reserve_cases (s : State) : (∀ next, s.reserve next = s.unanswered) ∨
    (∃ s', Mute s s' ∧ ∀ next, s.reserve next = s') ∨ ∃ id, ∀ next, s.reserve next = next id := by
  unfold reserve
  dsimp only
  generalize seek _ false none s.stack = sought
  cases sought with
  | refused x => exact .inr (.inl ⟨_, mute_report s .refused x, fun _ => rfl⟩)
  | nothing _ => exact .inl fun _ => rfl
  | found f _ =>
    cases f with
    | guard id kind owed => exact .inr (.inr ⟨id, fun _ => rfl⟩)
    | _ => exact .inl fun _ => rfl

theorem ask_cases (s : State) (key : Nat) (v : Val) :
    s.ask key v = s.unanswered ∨ Mute s (s.ask key v) := by
  unfold ask
  dsimp only
  generalize seek _ false none s.stack = sought
  cases sought with
  | refused x => exact .inr (mute_report s .refused x)
  | nothing _ => exact .inl rfl
  | found f _ =>
    cases f with
    | handle id key clause => exact .inr (.one (.asked id))
    | _ => exact .inl rfl

theorem begin_cases (s : State) (p : Prog) : Outcome s fun breaks => s.begin breaks p := by
  cases p with
  | host => exact start_cases s none
  | acquire release =>
    rcases reserve_cases s with same | ⟨s', mute, same⟩ | ⟨id, same⟩
    · have rule : (fun breaks => s.begin breaks (.acquire release)) = fun _ => s.unanswered :=
        funext fun _ => same _
      rw [rule]
      exact unanswered_cases s
    · exact .inl ⟨s', mute, fun _ => same _⟩
    · have rule : (fun breaks => s.begin breaks (.acquire release)) =
          fun breaks => s.start breaks (some (id, release)) := funext fun _ => same _
      rw [rule]
      exact start_cases s _
  | finalizer cleanup =>
    rcases reserve_cases s with same | ⟨s', mute, same⟩ | ⟨id, same⟩
    · have rule : (fun breaks => s.begin breaks (.finalizer cleanup)) = fun _ => s.unanswered :=
        funext fun _ => same _
      rw [rule]
      exact unanswered_cases s
    · exact .inl ⟨s', mute, fun _ => same _⟩
    · exact .inl ⟨s.finalize cleanup id, .one (.owned s.fresh id), fun _ => same _⟩
  | stop reason =>
    refine .inl ⟨s.stop reason, ?_, fun _ => rfl⟩
    unfold stop
    dsimp only
    split
    · exact mute_report s _ _
    · exact .one (.stopped reason _)
    · exact .one (.stopped reason none)
    · exact mute_throw s _ (by simp)
  | ask key v =>
    show Outcome s fun _ => s.ask key v
    rcases ask_cases s key v with same | mute
    · rw [same]
      exact unanswered_cases s
    · exact .inl ⟨_, mute, fun _ => rfl⟩
  | code label => exact .inl ⟨_, .one (.code label), fun _ => rfl⟩
  | raise e => exact .inl ⟨_, mute_throw s e (by_ := .code) (by simp), fun _ => rfl⟩
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    exact .inl ⟨_, .one (.enter s.fresh _), fun _ => rfl⟩
  | _ => exact .inl ⟨_, .none, fun _ => rfl⟩

theorem trace_hear (s : State) (cancel : Option Err) : (s.hear cancel).trace =
    s.trace ++ (if s.aborted.isSome = true then [] else cancel.toList.map Event.cancel) := by
  cases aborted : s.aborted <;> cases cancel <;> simp [hear, aborted, emit]

end State

/-! ## When the reader waits -/

theorem reachEnd_waits {now : Now} (h : isWaiting now.way = false) :
    isWaiting now.reachEnd.way = false := by
  unfold Now.reachEnd
  dsimp only
  repeat' split
  all_goals first | exact h | rfl

theorem before_waits {now : Now} (h : isWaiting now.way = false) (e : Event) :
    isWaiting (now.before e).way = false := by
  cases e <;> first | exact h | exact reachEnd_waits h

theorem after_waits (out : Out) : isWaiting (Way.after out) = false := by cases out <;> rfl

theorem run_waits (now : Now) : isWaiting now.run.way = false := by
  unfold Now.run
  split <;> rfl

theorem leave_waits {now : Now} (h : isWaiting now.way = false) (how : Ending) :
    isWaiting (now.leave how).way = false := by
  unfold Now.leave
  split
  · dsimp only
    split
    · exact h
    · rfl
  · split <;> first | exact h | exact after_waits _
  · rfl
  · exact after_waits _
  · exact h

theorem throw_waits (now : Now) (no : Nat) (e : Err) (by_ : By) :
    isWaiting (now.throw no e by_).way = false := by
  unfold Now.throw
  split
  · rfl
  · rfl
  · split <;> rfl
  · rfl

/-- Only the start of a step makes the reader wait. -/
theorem react_waits {now : Now} (h : isWaiting now.way = false) {e : Event}
    (other : isBegan e = false) : isWaiting (now.react e).way = false := by
  have b := before_waits h e
  unfold Now.react
  generalize now.before e = now at b
  cases e with
  | began => exact Bool.noConfusion other
  | start | owned | settled | cancel | answered => exact b
  | code | enter | asked => exact run_waits _
  | seen =>
    show isWaiting now.look.way = false
    unfold Now.look
    split <;> first | rfl | exact b
  | ended step reply => cases reply <;> rfl
  | raised => exact throw_waits _ _ _ _
  | noticed no =>
    show isWaiting (now.notice no).way = false
    unfold Now.notice
    split <;> first | rfl | exact b
  | left _ _ how => exact leave_waits b how
  | _ => rfl

theorem reads_waits {now : Now} (h : isWaiting now.way = false) {more : Trace}
    (other : more.any isBegan = false) : isWaiting (more.foldl Now.react now).way = false := by
  induction more generalizing now with
  | nil => exact h
  | cons e es ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at other
    exact ih (react_waits h other.1) other.2

/-! ## The trace and the state between two steps -/

/-- Three facts about the state that the trace shows: the cancellation, whether the run is over, and
that the machine waits if the reader does. -/
structure TraceAgrees (s : State) : Prop where
  canceled : canceledBy s.trace = s.aborted
  over : s.trace.any isEnd = true ↔ s.mode = .settled
  waits : isWaiting (read s.trace).way = true → isWait s.mode = true

/-- The answer that the trace has to record. -/
def repliesTo (way : Way) (i : Input) : Trace :=
  match way with
  | .waits id => if i.reply = .pending then [] else [.ended id i.reply]
  | _ => []

theorem told_eq (past : Trace) (i : Input) : told past i =
    (if (past.any isEnd || (canceledBy past).isSome) = true then []
      else i.cancel.toList.map Event.cancel) ++ repliesTo (read past).way i := rfl

/-- The news of a step begins with the cancellation that the machine hears. -/
theorem TraceAgrees.told_going {s : State} (known : TraceAgrees s) (going : s.mode ≠ .settled)
    (i : Input) : told s.trace i =
      (if s.aborted.isSome = true then [] else i.cancel.toList.map Event.cancel) ++
      repliesTo (read s.trace).way i := by
  have open_ : s.trace.any isEnd = false := by
    cases ends : s.trace.any isEnd with
    | false => rfl
    | true => exact absurd (known.over.mp ends) going
  rw [told_eq, known.canceled, open_, Bool.false_or]

theorem repliesTo_calm {way : Way} (h : isWaiting way = false) (i : Input) :
    repliesTo way i = [] := by
  cases way <;> first | rfl | exact Bool.noConfusion h

theorem TraceAgrees.calm {s : State} (known : TraceAgrees s) (other : isWait s.mode = false) :
    isWaiting (read s.trace).way = false := by
  cases way : isWaiting (read s.trace).way with
  | false => rfl
  | true => rw [known.waits way] at other; exact other

/-- What one step records: the news, and then the rest. -/
structure StepTells (s : State) (i : Input) (rest calm : Trace) : Prop where
  trace : (step i s).trace = s.trace ++ (told s.trace i ++ rest)
  calmly : (step { i with breaks := none } s).trace = s.trace ++ (told s.trace i ++ calm)
  fine : RestFits i.breaks rest calm
  over : rest.any isEnd = true ↔ (step i s).mode = .settled
  waits : rest.any isBegan = true → isWait (step i s).mode = true

/-- A step whose rule is mute after the news. -/
theorem StepTells.of_mute {s s' : State} {i : Input} {heard : State}
    (news : heard.trace = s.trace ++ told s.trace i) (going : heard.mode ≠ .settled)
    (mute : heard.Mute s') (rule : step i s = s')
    (calmly : step { i with breaks := none } s = s') : ∃ rest calm, StepTells s i rest calm := by
  obtain ⟨⟨more, trace, all⟩, goes⟩ := mute
  obtain ⟨fine, ends, begins⟩ := fine_mute (breaks := i.breaks) all
  have grown : s'.trace = s.trace ++ (told s.trace i ++ more) := by
    rw [trace, news, List.append_assoc]
  refine ⟨more, more, by rw [rule, grown], by rw [calmly, grown], fine, ?_, ?_⟩
  · rw [ends, rule]
    exact ⟨fun h => Bool.noConfusion h, fun h => absurd (goes h) going⟩
  · rw [begins]
    exact fun h => Bool.noConfusion h

theorem records {s : State} (inStep : InStep s) (known : TraceAgrees s) (going : s.mode ≠ .settled)
    (i : Input) : ∃ rest calm, StepTells s i rest calm := by
  have heard := s.trace_hear i.cancel
  obtain ⟨sameMode, sameStack, _⟩ := State.hear_same s i.cancel
  have goes : (s.hear i.cancel).mode ≠ .settled := by rw [sameMode]; exact going
  have news (calm : isWait s.mode = false) :
      (s.hear i.cancel).trace = s.trace ++ told s.trace i := by
    rw [known.told_going going, repliesTo_calm (known.calm calm), List.append_nil]
    exact heard
  cases mode : s.mode with
  | settled => exact absurd mode going
  | ready p =>
    have news := news (by rw [mode]; rfl)
    cases aborted : (s.hear i.cancel).aborted with
    | some reason =>
      exact StepTells.of_mute news goes (State.mute_look _ (.value 0))
        (by simp only [step, mode, aborted]) (by simp only [step, mode, aborted])
    | none =>
      have same : s.hear i.cancel = s := by
        unfold State.hear at aborted ⊢
        split
        · rename_i none_ some_
          simp [none_, some_, State.emit] at aborted
        · rfl
      rw [same] at news goes
      exact StepTells.of_mute (s' := { s with mode := .run p }.emit [.start]) news goes
        (.one .start) (by simp only [step, mode, aborted]) (by simp only [step, mode, aborted])
  | run p =>
    have news := news (by rw [mode]; rfl)
    have rule (breaks : Option Err) : step { i with breaks } s =
        (s.hear i.cancel).begin breaks p := by simp only [step, mode]
    have own : step i s = (s.hear i.cancel).begin i.breaks p := rule i.breaks
    have outcome := State.begin_cases (s.hear i.cancel) p
    unfold State.Outcome at outcome
    dsimp only at outcome
    rcases outcome with
      ⟨s', mute, same⟩ | ⟨⟨no, opens, begins⟩, waits, fails⟩ |
        ⟨s', ⟨no, opens, begins⟩, waits, same⟩ | ⟨s', ⟨no, raised⟩, open_, same⟩
    · exact StepTells.of_mute news goes mute (own.trans (same _)) ((rule none).trans (same _))
    · have calmly : (step { i with breaks := none } s).trace =
          s.trace ++ (told s.trace i ++ [.began no opens false]) := by
        rw [rule none, begins, news, List.append_assoc]
      cases breaks : i.breaks with
      | none =>
        rw [breaks] at own
        refine ⟨_, _, by rw [own, begins, news, List.append_assoc], calmly,
          by rw [breaks]; exact ⟨rfl, rfl, rfl⟩, ?_, fun _ => by rw [own]; exact waits⟩
        rw [own]
        exact ⟨fun h => Bool.noConfusion h,
          fun h => by rw [h] at waits; exact Bool.noConfusion waits⟩
      | some e =>
        rw [breaks] at own
        obtain ⟨⟨no', raised⟩, open_⟩ := fails e
        refine ⟨_, _, by rw [own, raised, news, List.append_assoc], calmly,
          by rw [breaks]; exact ⟨rfl, rfl, rfl⟩, ?_, fun h => Bool.noConfusion h⟩
        rw [own]
        exact ⟨fun h => Bool.noConfusion h, fun h => absurd h open_⟩
    · have grown : s'.trace = s.trace ++ (told s.trace i ++ [.began no opens true]) := by
        rw [begins, news, List.append_assoc]
      have mine := own.trans (same _)
      refine ⟨_, _, by rw [mine, grown], by rw [rule none, same, grown], ⟨rfl, rfl, rfl⟩,
        ?_, fun _ => by rw [mine]; exact waits⟩
      rw [mine]
      exact ⟨fun h => Bool.noConfusion h,
        fun h => by rw [h] at waits; exact Bool.noConfusion waits⟩
    · have grown : s'.trace = s.trace ++ (told s.trace i ++ [.raised no .unhandled .runner]) := by
        rw [raised, news, List.append_assoc]
      have mine := own.trans (same _)
      refine ⟨_, _, by rw [mine, grown], by rw [rule none, same, grown], ⟨rfl, rfl, rfl⟩, ?_,
        fun h => Bool.noConfusion h⟩
      rw [mine]
      exact ⟨fun h => Bool.noConfusion h, fun h => absurd h open_⟩
  | wait id opens =>
    have way : (read s.trace).way = .waits id := by
      have at_ := inStep.matches.2
      rw [mode] at at_
      exact at_.1
    have told_ := known.told_going going i
    rw [way] at told_
    have rule (breaks : Option Err) : step { i with breaks } s =
        (s.hear i.cancel).answer id opens i.reply := by simp only [step, mode]
    by_cases came : i.reply = .pending
    · have quiet : told s.trace i =
          (if s.aborted.isSome = true then [] else i.cancel.toList.map Event.cancel) := by
        rw [told_]; simp [repliesTo, came]
      have still (breaks : Option Err) : step { i with breaks } s = s.hear i.cancel := by
        rw [rule, came]; rfl
      exact StepTells.of_mute (s' := s.hear i.cancel) (by rw [quiet]; exact heard) goes
        (.none rfl fun h => h) (still i.breaks) (still none)
    · refine StepTells.of_mute (heard := (s.hear i.cancel).emit [.ended id i.reply]) ?_ goes
        (State.mute_answer _ id opens came) (rule i.breaks) (rule none)
      rw [told_]
      simp only [State.emit, heard, repliesTo, ite_eq_right came, List.append_assoc]
  | out o =>
    have news := news (by rw [mode]; rfl)
    cases stack : (s.hear i.cancel).stack with
    | cons f k =>
      have mute := State.mute_pass { s.hear i.cancel with stack := k } o f
      exact StepTells.of_mute (heard := { s.hear i.cancel with stack := k }) news goes mute
        (by simp only [step, mode, stack]) (by simp only [step, mode, stack])
    | nil =>
      have rule (breaks : Option Err) : step { i with breaks } s =
          (s.hear i.cancel).settle o := by simp only [step, mode, stack]
      have mine : step i s = (s.hear i.cancel).settle o := rule i.breaks
      obtain ⟨primary, ends⟩ : ∃ primary, ((s.hear i.cancel).settle o).trace =
          (s.hear i.cancel).trace ++ [.settled primary (s.hear i.cancel).errors] := ⟨_, rfl⟩
      refine ⟨_, _, by rw [mine, ends, news, List.append_assoc],
        by rw [rule none, ends, news, List.append_assoc], ⟨rfl, rfl, rfl⟩, ?_,
        fun h => Bool.noConfusion h⟩
      rw [mine]
      exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Every step keeps what the trace says -/

theorem canceledBy_append (t more : Trace) :
    canceledBy (t ++ more) = (canceledBy t).or (canceledBy more) := by
  unfold canceledBy
  exact List.findSome?_append

theorem canceledBy_allowed {breaks : Option Err} {rest : Trace}
    (h : rest.all (isAllowed breaks) = true) : canceledBy rest = none := by
  induction rest with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases e with
    | cancel => exact Bool.noConfusion h.1
    | _ => exact ih h.2

theorem repliesTo_events (way : Way) (i : Input) : canceledBy (repliesTo way i) = none ∧
    (repliesTo way i).any isEnd = false ∧ (repliesTo way i).any isBegan = false ∧
      (repliesTo way i).any isFreeStep = false ∧ (repliesTo way i).filterMap failureOf = [] := by
  unfold repliesTo
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem told_events (past : Trace) (i : Input) : (told past i).any isEnd = false ∧
    (told past i).any isBegan = false ∧ (told past i).any isFreeStep = false ∧
      (told past i).filterMap failureOf = [] := by
  obtain ⟨_, ends, begins, free, failures⟩ := repliesTo_events (read past).way i
  rw [told_eq, List.any_append, List.any_append, List.any_append, List.filterMap_append, ends,
    begins, free, failures]
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · cases i.cancel <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem TraceAgrees.step {s : State} (inStep : InStep s) (known : TraceAgrees s) (i : Input) :
    TraceAgrees (step i s) := by
  by_cases going : s.mode = .settled
  · rw [Canceled.settled_step (by simp [IsSettled, going])]
    exact known
  · obtain ⟨rest, calm, records⟩ := records inStep known going i
    obtain ⟨ends, begins, _⟩ := told_events s.trace i
    have open_ : s.trace.any isEnd = false := by
      cases ended : s.trace.any isEnd with
      | false => rfl
      | true => exact absurd (known.over.mp ended) going
    have open_step : ¬IsSettled s := by simp [IsSettled]
    refine ⟨?_, ?_, fun waits => ?_⟩
    · rw [Canceled.aborted_step i open_step, records.trace, canceledBy_append,
        canceledBy_append, canceledBy_allowed records.fine.2.2, known.canceled,
        known.told_going going, canceledBy_append, (repliesTo_events _ i).1]
      cases aborted : s.aborted <;> cases cancel : i.cancel <;>
        simp [State.hear, aborted, State.emit, canceledBy]
    · rw [records.trace, List.any_append, List.any_append, open_, ends, Bool.false_or,
        Bool.false_or]
      exact records.over
    · cases began : rest.any isBegan with
      | true => exact records.waits began
      | false =>
        rw [records.trace, read_append, List.foldl_append] at waits
        cases wait : isWait s.mode with
        | false =>
          have := reads_waits (reads_waits (known.calm wait) begins) began
          rw [this] at waits
          exact Bool.noConfusion waits
        | true =>
          cases mode : s.mode with
          | wait id opens =>
            by_cases came : i.reply = .pending
            · have still : Cringle.Tracked.step i s = s.hear i.cancel := by
                simp only [Cringle.Tracked.step, mode, came]; rfl
              rw [still, (State.hear_same s i.cancel).1]
              exact wait
            · have way : (read s.trace).way = .waits id := by
                have at_ := inStep.matches.2
                rw [mode] at at_
                exact at_.1
              rw [known.told_going going, way] at waits
              simp only [repliesTo, ite_eq_right came, List.foldl_append, List.foldl_cons,
                List.foldl_nil] at waits
              have ended (now : Now) : isWaiting (now.react (.ended id i.reply)).way = false := by
                cases i.reply <;> rfl
              rw [reads_waits (ended _) began] at waits
              exact Bool.noConfusion waits
          | _ => rw [mode] at wait; exact Bool.noConfusion wait

theorem known_run (p : Prog) (world : List Input) : TraceAgrees (run p world) := by
  have from_ : ∀ s, InStep s → TraceAgrees s →
      TraceAgrees (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ _ known => known
    | cons i rest ih =>
      exact fun s inStep known => ih _ (inStep_step inStep i) (known.step inStep i)
  exact from_ _ (inStep_run p []) ⟨rfl, ⟨fun h => Bool.noConfusion h, fun h => Mode.noConfusion h⟩,
    fun h => Bool.noConfusion h⟩

/-! ## C0b -/

theorem follows {past rest calm : Trace} {i : Input} (fine : RestFits i.breaks rest calm) :
    followsWorld past i (told past i ++ rest) (told past i ++ calm) = true := by
  have reads : followsWorld past i (told past i ++ rest) (told past i ++ calm) =
      ((told past i).isPrefixOf (told past i ++ rest) &&
        decide (((told past i ++ rest).drop (told past i).length).filterMap failureOf =
          if (told past i ++ calm).any isFreeStep = true then i.breaks.toList
          else (told past i ++ calm).filterMap failureOf) &&
        ((told past i ++ calm).filterMap failureOf).all (· = .unhandled) &&
        ((told past i ++ rest).drop (told past i).length).all (isAllowed i.breaks)) := rfl
  obtain ⟨_, _, free, failures⟩ := told_events past i
  rw [reads, List.drop_left, List.any_append, free, Bool.false_or, List.filterMap_append, failures,
    List.nil_append, fine.2.1, fine.2.2, decide_eq_true fine.1,
    List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)]
  rfl

/-- **C0b. Each step records the first cancellation, if the run is not over, the awaited answer and
a failure of the runner that counts.** ClaimOfWorld.lean says which ones count. -/
theorem recordsWorld_always : C0b := by
  refine fun p => ⟨rfl, fun world i => ?_⟩
  have last (i : Input) : run p (world ++ [i]) = step i (run p world) := by
    simp [run, List.foldl_append]
  have inStep := inStep_run p world
  have known := known_run p world
  rw [last, last]
  generalize run p world = s at inStep known
  by_cases going : s.mode = .settled
  · have over : IsSettled s := by simp [IsSettled, going]
    have none_ : told s.trace i = [] := by
      rw [told_eq, known.over.mpr going, Bool.true_or, ite_eq_left rfl,
        repliesTo_calm (known.calm (by rw [going]; rfl))]
      rfl
    refine ⟨[], [], by rw [Canceled.settled_step over, List.append_nil],
      by rw [Canceled.settled_step over, List.append_nil], ?_⟩
    have := follows (past := s.trace) (i := i) (rest := []) (calm := []) ⟨rfl, rfl, rfl⟩
    rwa [none_] at this
  · obtain ⟨rest, calm, records⟩ := records inStep known going i
    exact ⟨_, _, records.trace, records.calmly, follows records.fine⟩

end Cringle.Tracked
