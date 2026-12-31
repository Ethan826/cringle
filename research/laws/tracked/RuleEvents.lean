import ChecksAhead
import Announce
/-! Which events a rule of the machine can record.

Most rules record only inner events: no line of the program's own code, no answer of the host,
no cancellation and not the end of the run. If one of them records that the runner saw a
cancellation, then the caller has canceled. `State.Adds` says this for a rule, and `begin`,
`answer`, `hear` and `settle` are the rules that also record something else.

`Concludes` is for a check that looks at the events after a line. It says that every line so far
has what it asks for, whatever comes later. C5 uses both, and nothing here depends on C5. -/
namespace Cringle.Tracked

/-- The events that a rule records by itself, without a line of code or news from outside. -/
def isInner (canceled : Option Err) : Event → Bool
  | .seen => canceled.isSome
  | .code _ | .cancel _ | .ended .. | .raised _ _ .host | .settled .. => false
  | _ => true

namespace State

/-- From `s` to `s'`, the trace grows by inner events only, and nobody cancels. -/
structure Adds (s s' : State) : Prop where
  grows : ∃ more, s'.trace = s.trace ++ more ∧ more.all (isInner s.aborted) = true
  aborted : s'.aborted = s.aborted

theorem Adds.none {s s' : State} (trace : s'.trace = s.trace := by rfl)
    (aborted : s'.aborted = s.aborted := by rfl) : Adds s s' :=
  ⟨⟨[], by simp [trace], rfl⟩, aborted⟩

theorem Adds.one {s s' : State} (e : Event) (trace : s'.trace = s.trace ++ [e] := by rfl)
    (inner : isInner s.aborted e = true := by rfl) (aborted : s'.aborted = s.aborted := by rfl) :
    Adds s s' :=
  ⟨⟨[e], trace, by simp [inner]⟩, aborted⟩

theorem Adds.trans {a b c : State} (h : Adds a b) (h' : Adds b c) : Adds a c := by
  obtain ⟨⟨m, trace, inner⟩, same⟩ := h
  obtain ⟨⟨m', trace', inner'⟩, same'⟩ := h'
  rw [same] at inner'
  exact ⟨⟨m ++ m', by rw [trace', trace, List.append_assoc],
    by rw [List.all_append, inner, inner']; rfl⟩, same'.trans same⟩

theorem adds_notice (s : State) (no : Nat) : Adds s (s.notice no) := by
  unfold notice
  split
  · exact .none
  · exact .one (.noticed no)

theorem adds_note (s : State) (es : List (Nat × Err)) : Adds s (s.note es) := by
  suffices ∀ s : State, Adds s (es.foldl (fun s e => s.notice e.1) s) from
    (this s).trans .none
  induction es with
  | nil => exact fun _ => .none
  | cons e es ih => exact fun s => (adds_notice s _).trans (ih _)

/-- Any throw but that of the host. -/
theorem adds_throw (s : State) (e : Err) {by_ : By} (other : by_ ≠ .host) :
    Adds s (s.throw e by_) :=
  .one (.raised s.fresh e by_) rfl (by cases by_ <;> first | rfl | exact absurd rfl other)

/-- The library reports that closed code may not go on. -/
theorem adds_report (s : State) (e : Err) (x : Exit) :
    Adds s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) :=
  (Adds.one (s' := { s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library])
    (.raised s.fresh e .library)).trans ((adds_note _ _).trans .none)

theorem adds_look (s : State) (o : Out) : Adds s (s.look o) := by
  unfold look
  split
  · rename_i canceled _; exact .one .seen rfl (by rw [canceled]; rfl)
  · rename_i canceled _; exact .one .seen rfl (by rw [canceled]; rfl)
  · exact .none

theorem adds_endBlock (s : State) (out : Out) : Adds s (s.endBlock out) := by
  unfold endBlock
  split
  · exact adds_report s _ _
  · exact (adds_note s _).trans (adds_report _ _ _)
  · exact adds_look s _

theorem adds_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    Adds s (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (adds_note s _).trans (adds_look _ _)
    · exact (adds_throw s _ (by simp)).trans (adds_endBlock _ _)
  · exact adds_endBlock s _

theorem adds_tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) : Adds s (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    exact (Adds.one (s' := s.emit [.left id kind .finished]) (.left id kind .finished)).trans
      (adds_finish _ _ _)
  | cons job rest =>
    exact ⟨⟨job.resource.toList.map (.release · id), rfl,
      by cases job.resource <;> rfl⟩, rfl⟩

theorem adds_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    Adds s (s.endFinally id out tail result) := by
  unfold endFinally
  cases result <;> cases tail <;> exact .one (.left id .plain _)

theorem adds_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) : Adds s (s.recovered id reason pick next) := by
  refine Adds.trans (b := s.emit [.closed id]) (.one (.closed id)) ?_
  unfold recovered
  dsimp only
  split
  · exact (adds_throw _ _ (by simp)).trans (adds_endBlock _ _)
  · exact adds_report _ _ _
  · exact adds_look _ _
  · exact .one (.enter _ .replacement)

/-- An outcome goes through one frame. -/
theorem adds_pass (s : State) (o : Out) (f : Frame) : Adds s (s.pass o f) := by
  cases f with
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Adds s (if to = some id then _ else _)
        split
        · exact adds_recovered s id reason _ next
        · exact .one (.left id .recovery .finished)
      | _ => exact .one (.left id .recovery .finished)
    | _ => exact .one (.left id .recovery .finished)
  | clause id =>
    have answered (why : Why) : Adds s (s.emit [.answered id why]) := .one (.answered id why)
    cases o with
    | leave x => exact .one (.answered id _)
    | _ => exact (answered _).trans (adds_look _ _)
  | tryFinally id cleanup tail => exact .one (.clean id .plain _)
  | inFinally id out tail => exact adds_endFinally s id out tail o
  | closer x => cases o <;> first | exact .none | exact (adds_note s _).trans .none
  | guard id kind owed =>
    have cleans (s : State) : Adds s (s.emit [.clean id kind (why o)]) := .one (.clean id kind _)
    cases o with
    | thrown no e => exact (adds_notice s no).trans ((cleans _).trans (adds_tidy _ _ _ _ _ _))
    | _ => exact (cleans s).trans (adds_tidy _ _ _ _ _ _)
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact (adds_notice s no).trans (adds_tidy _ _ _ _ _ _)
      | _ => exact (adds_note s _).trans (adds_tidy _ _ _ _ _ _)
    | _ => cases out <;> exact adds_tidy _ _ _ _ _ _
  | tryCatch next =>
    cases o with
    | thrown no e => exact .one (.caught no)
    | _ => exact .none
  | handle id => exact .one (.left id .handler .finished)
  | replacement id => exact .one (.left id .replacement .finished)
  | callee id => exact .one (.left id .generator .finished)
  | _ => cases o <;> exact .none

theorem adds_start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    {by_ : By} (ends : by_.endsRun = true := by rfl) : Adds s (s.start breaks opens by_) := by
  unfold start
  split
  · exact adds_report s _ _
  · exact adds_look s _
  · have other : by_ ≠ .host := by rcases By.either ends with rfl | rfl <;> simp
    exact (adds_throw s _ other).trans .none
  · exact .one (.began ..)

theorem adds_unanswered (s : State) : Adds s s.unanswered := by
  unfold unanswered
  split
  · exact adds_start s _ none
  · exact adds_throw s _ (by simp)

theorem adds_reserve (s : State) {next : Id → State} (goes : ∀ id, Adds s (next id)) :
    Adds s (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact adds_report s _ _
  · exact goes _
  · exact adds_unanswered s

/-- The first piece of a program, unless it is a line of code. -/
theorem adds_begin (s : State) (breaks : Option Err) {p : Prog}
    (other : ∀ label, p ≠ .code label) : Adds s (s.begin breaks p) := by
  cases p with
  | code label => exact absurd rfl (other label)
  | host => exact adds_start s breaks none
  | acquire release => exact adds_reserve s fun _ => adds_start s breaks _
  | finalizer cleanup => exact adds_reserve s fun scope => .one (.owned s.fresh scope)
  | stop reason =>
    show Adds s (s.stop reason)
    unfold stop
    dsimp only
    split
    · exact adds_report s _ _
    · exact .one (.stopped reason _)
    · exact .one (.stopped reason none)
    · exact adds_throw s _ (by simp)
  | ask key v =>
    show Adds s (s.ask key v)
    unfold ask
    dsimp only
    split
    · exact adds_report s _ _
    · exact .one (.asked _)
    · exact adds_unanswered s
  | raise e => exact adds_throw s _ (by simp)
  | call | handle | recover | tryFinally | ensuring | «scoped» => exact .one (.enter s.fresh _)
  | _ => exact .none

/-- The host answers a step with success. -/
theorem adds_answer_ok (s : State) (step : Id) (opens : Option (Id × (Val → Prog))) (v : Val) :
    Adds (s.emit [.ended step (.ok v)]) (s.answer step opens (.ok v)) := by
  cases opens with
  | none => exact adds_look _ _
  | some pair =>
    exact Adds.trans (b := State.emit { s.emit [.ended step (.ok v)] with
      stack := own pair.1 ⟨step, pair.2 v⟩ s.stack } [.owned step pair.1])
      (.one (.owned step pair.1)) (adds_look _ _)

end State

/-! ## Checks that look ahead -/

/-- Each event of this trace has passed the check, whatever comes later. -/
def Concludes (check : Now → Event → Now → Trace → Bool) (t : Trace) : Prop :=
  ∀ more, follow check more (read t) = true → follow check (t ++ more) = true

variable {check : Now → Event → Now → Trace → Bool} {t : Trace}

theorem Concludes.now (h : Concludes check t) : follow check t = true := by
  simpa using h [] rfl

theorem Concludes.snoc (h : Concludes check t) {e : Event}
    (passes : ∀ future, check ((read t).before e) e ((read t).react e) future = true) :
    Concludes check (t ++ [e]) := by
  intro more next
  rw [List.append_assoc]
  refine h _ ?_
  rw [read_snoc] at next
  exact Bool.and_eq_true_iff.mpr ⟨passes more, next⟩

theorem Concludes.append (h : Concludes check t) {more : Trace}
    (passes : ∀ e ∈ more, ∀ before after future, check before e after future = true) :
    Concludes check (t ++ more) := by
  induction more generalizing t with
  | nil => simpa using h
  | cons e more ih =>
    have := ih (h.snoc fun _ => passes e (by simp) _ _ _) fun e m => passes e (by simp [m])
    simpa using this

/-- The last line still waits for what the check asks for. Only cancellations have come since. -/
def Waiting (check : Now → Event → Now → Trace → Bool) (label : Nat) (t : Trace) : Prop :=
  ∃ old cancels, t = old ++ .code label :: cancels ∧ Concludes check old ∧
    ∀ e ∈ cancels, ∃ reason, e = .cancel reason

theorem Concludes.waiting (h : Concludes check t) (label : Nat) :
    Waiting check label (t ++ [.code label]) := ⟨t, [], rfl, h, by simp⟩

theorem Waiting.cancel {label : Nat} (h : Waiting check label t) (reason : Err) :
    Waiting check label (t ++ [.cancel reason]) := by
  obtain ⟨old, cancels, rfl, before, all⟩ := h
  refine ⟨old, cancels ++ [.cancel reason], by simp, before, fun e m => ?_⟩
  rcases List.mem_append.mp m with m | m
  · exact all e m
  · exact ⟨reason, List.mem_singleton.mp m⟩

/-- The line gets it, and only the events after the cancellations are left to check. -/
theorem Waiting.follow {label : Nat} (h : Waiting check label t) (more : Trace)
    (cancel : ∀ before reason after future, check before (.cancel reason) after future = true)
    (line : ∀ before after cancels, (∀ e ∈ cancels, ∃ reason, e = .cancel reason) →
      check before (.code label) after (cancels ++ more) = true)
    (rest : follow check more (read t) = true) : follow check (t ++ more) = true := by
  obtain ⟨old, cancels, rfl, before, all⟩ := h
  rw [List.append_assoc]
  refine before _ (Bool.and_eq_true_iff.mpr ⟨line _ _ _ all, ?_⟩)
  rw [read_append] at rest
  show follow check (cancels ++ more) ((read old).react (.code label)) = true
  replace rest : follow check more
    (cancels.foldl Now.react ((read old).react (.code label))) = true := rest
  generalize (read old).react (.code label) = now at rest
  induction cancels generalizing now with
  | nil => exact rest
  | cons e es ih =>
    obtain ⟨reason, rfl⟩ := all e (by simp)
    exact Bool.and_eq_true_iff.mpr ⟨cancel _ _ _ _,
      ih (fun e m => all e (by simp [m])) _ rest⟩

end Cringle.Tracked
