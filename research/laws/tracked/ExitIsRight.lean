import ErrorsTold
import ValueReturned
/-! The proof of C5: an abort is told apart from another rejection, and the exit says what ended
the run.

The first two parts need `Judged`. The trace is right so far, no rejection still waits to be
thrown, and the reader knows of a cancellation just when the machine does. Only three rules need
an argument of their own: a step that the host rejects, a cancellation, and the end of the run.
All others record inner events (RuleEvents.lean), which cannot break these checks.

ValueReturned.lean proves the third part, about announced programs. -/
namespace Cringle.Tracked

/-! ## Rejections and exits -/

/-- What `throwsRejections` asks at one event. -/
def isThrown (before : Now) (e : Event) : Bool :=
  match before.way, e with
  | .fails err .host, _ => isDue before err .host e
  | _, .raised _ _ .host => false
  | _, _ => true

/-- What `exitIsRight` asks at one event. -/
def isExit (before : Now) (e : Event) : Bool :=
  match e with
  | .settled (.done _) _ => before.way = .runs
  | .settled primary _ => before.exit = some primary
  | .seen => before.canceled.isSome
  | _ => true

/-- Both checks at one event. -/
def isToldApart (before : Now) (e : Event) : Bool := isThrown before e && isExit before e

theorem follow_isToldApart (t : Trace) :
    follow (fun before e _ _ => isToldApart before e) t = true ↔
      throwsRejections t = true ∧ exitIsRight t = true := by
  show follow (fun before e _ _ => isThrown before e && isExit before e) t = true ↔ _
  rw [follow_and (fun before e _ _ => isThrown before e) (fun before e _ _ => isExit before e),
    Bool.and_eq_true_iff]
  exact Iff.rfl

/-- No rejection of the host waits to be thrown. -/
def Now.isCalm (now : Now) : Prop := ∀ err, now.way ≠ .fails err .host

theorem reachEnd_calm {now : Now} (h : now.isCalm) : now.reachEnd.isCalm := by
  unfold Now.reachEnd
  dsimp only
  split <;> (try split) <;> (try simp only [Bool.false_or]) <;> (try split) <;>
    first | exact h | (intro _ way; simp at way)

theorem before_calm {now : Now} (h : now.isCalm) (e : Event) : (now.before e).isCalm := by
  cases e <;> first | exact h | exact reachEnd_calm h

theorem leave_calm {now : Now} (h : now.isCalm) (how : Ending) : (now.leave how).isCalm := by
  have after (out : Out) : ∀ err, Way.after out ≠ .fails err .host := by
    cases out <;> simp [Way.after]
  unfold Now.leave
  split
  · intro err
    dsimp only
    split
    · exact h err
    · simp
  · split <;> first | exact h | exact after _
  · simp [Now.isCalm]
  · exact after _
  · exact h

theorem throw_calm (now : Now) (no : Nat) (e : Err) (by_ : By) : (now.throw no e by_).isCalm := by
  unfold Now.throw
  split <;> (try split) <;> simp [Now.isCalm]

theorem run_calm (now : Now) : now.run.isCalm := by
  unfold Now.run; split <;> simp [Now.isCalm]

/-- Only a rejection makes one due. -/
theorem react_calm {now : Now} (h : now.isCalm) {e : Event}
    (other : ∀ step err, e ≠ .ended step (.fail err)) : (now.react e).isCalm := by
  have b := before_calm h e
  unfold Now.react
  generalize now.before e = now at b
  cases e with
  | left => exact leave_calm b _
  | raised => exact throw_calm _ _ _ _
  | code | enter | asked => exact run_calm _
  | noticed => simp only [Now.next, Now.notice]; split <;> first | exact b | simp [Now.isCalm]
  | seen =>
    simp only [Now.next, Now.look]
    split <;> first | exact b | simp [Now.isCalm, Now.forget]
  | ended _ reply =>
    cases reply with
    | fail => exact absurd rfl (other _ _)
    | _ => simp [Now.next, Now.isCalm]
  | start | owned | settled | cancel | answered => exact b
  | _ => simp [Now.next, Now.isCalm, Now.forget]

theorem before_canceled (now : Now) (e : Event) : (now.before e).canceled = now.canceled := by
  cases e <;> first | rfl | exact reachEnd_canceled now

theorem run_canceled (now : Now) : now.run.canceled = now.canceled := by
  unfold Now.run; split <;> rfl

theorem throw_canceled (now : Now) (no : Nat) (e : Err) (by_ : By) :
    (now.throw no e by_).canceled = now.canceled := by
  unfold Now.throw
  split <;> (try split) <;> rfl

/-- Only a cancellation changes what the reader knows of one. -/
theorem react_canceled (now : Now) {e : Event} (other : ∀ reason, e ≠ .cancel reason) :
    (now.react e).canceled = now.canceled := by
  rw [← before_canceled now e]
  unfold Now.react
  generalize now.before e = now
  cases e with
  | cancel => exact absurd rfl (other _)
  | left => simp only [Now.next, Now.leave]; split <;> (try split) <;> rfl
  | raised => exact (throw_canceled _ _ _ _).trans (run_canceled _)
  | code | enter | asked | began => exact run_canceled _
  | noticed => simp only [Now.next, Now.notice]; split <;> rfl
  | seen => simp only [Now.next, Now.look]; split <;> simp_all [Now.forget]
  | ended _ reply => cases reply <;> rfl
  | _ => rfl

/-- The trace is right so far, no rejection waits, and the reader knows of this cancellation. -/
structure Judged (t : Trace) (canceled : Option Err) : Prop where
  right : follow (fun before e _ _ => isToldApart before e) t = true
  calm : (read t).isCalm
  canceled : (read t).canceled = canceled

/-- When no rejection waits, only a new one could break the first check. -/
theorem isThrown_of_calm {now : Now} (h : now.isCalm) {e : Event}
    (other : ∀ no err, e ≠ .raised no err .host) : isThrown now e = true := by
  unfold isThrown
  split
  · exact absurd (by assumption) (h _)
  · exact absurd rfl (other _ _)
  · rfl

/-- Both checks hold, in the form that `follow_snoc` leaves. -/
theorem apart {now : Now} {e : Event} (thrown : isThrown now e = true)
    (exit : isExit now e = true) : (true && isToldApart now e) = true := by
  simp [isToldApart, thrown, exit]

theorem Judged.snoc {t : Trace} {canceled : Option Err} (h : Judged t canceled) {e : Event}
    (raised : ∀ no err, e ≠ .raised no err .host) (exit : isExit ((read t).before e) e = true)
    (ended : ∀ step err, e ≠ .ended step (.fail err)) (cancel : ∀ reason, e ≠ .cancel reason) :
    Judged (t ++ [e]) canceled := by
  refine ⟨?_, ?_, ?_⟩
  · rw [follow_snoc (fun before e _ => isToldApart before e), h.right]
    exact apart (isThrown_of_calm (before_calm h.calm e) raised) exit
  · rw [read_snoc]; exact react_calm h.calm ended
  · rw [read_snoc, react_canceled _ cancel]; exact h.canceled

theorem Judged.inner {t : Trace} {canceled : Option Err} (h : Judged t canceled) {e : Event}
    (inner : isInner canceled e = true) : Judged (t ++ [e]) canceled := by
  refine h.snoc ?_ ?_ ?_ ?_
  · rintro _ _ rfl; simp [isInner] at inner
  · cases e <;> first | rfl | (simp [isInner] at inner; done) | skip
    show (read t).canceled.isSome = true
    rw [h.canceled]; exact inner
  · rintro _ _ rfl; simp [isInner] at inner
  · rintro _ rfl; simp [isInner] at inner

theorem Judged.adds {s s' : State} (h : Judged s.trace s.aborted) (adds : State.Adds s s') :
    Judged s'.trace s'.aborted := by
  obtain ⟨⟨more, trace, inner⟩, aborted⟩ := adds
  rw [trace, aborted]
  generalize s.trace = t at h
  clear trace
  induction more generalizing t with
  | nil => simpa using h
  | cons e more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at inner
    simpa using ih inner.2 _ (h.inner inner.1)

/-- After a rejection comes what is due: the look that sees the abort, or the error. -/
theorem Judged.rejected {t : Trace} {canceled : Option Err} (h : Judged t canceled) (step : Id)
    {err : Err} {e : Event} (is : e = .seen ∨ ∃ no, e = .raised no err .host)
    (due : isDue { read t with way := .fails err .host } err .host e = true) :
    Judged (t ++ [.ended step (.fail err)] ++ [e]) canceled := by
  have reads : read (t ++ [.ended step (.fail err)]) = { read t with way := .fails err .host } :=
    read_snoc _ _
  have same : (read t).react (.ended step (.fail err)) = { read t with way := .fails err .host } :=
    rfl
  have seen : e = .seen → canceled.isSome = true := by
    rintro rfl
    rw [← h.canceled]
    cases none_ : (read t).canceled <;> simp_all [isDue]
  refine ⟨?_, ?_, ?_⟩
  · rw [follow_snoc (fun before e _ => isToldApart before e),
      follow_snoc (fun before e _ => isToldApart before e), h.right, reads]
    refine Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · exact apart (isThrown_of_calm h.calm (by simp)) rfl
    · rcases is with rfl | ⟨_, rfl⟩ <;> exact due
    · rcases is with rfl | ⟨_, rfl⟩
      · exact (congrArg Option.isSome h.canceled).trans (seen rfl)
      · rfl
  · rw [read_snoc, reads]
    rcases is with rfl | ⟨_, rfl⟩
    · have some_ := seen rfl
      rw [← h.canceled] at some_
      obtain ⟨reason, canceled⟩ := Option.isSome_iff_exists.mp some_
      simp [Now.react, Now.before, Now.next, Now.look, canceled, Now.isCalm]
    · exact throw_calm _ _ _ _
  · rw [read_snoc, reads, react_canceled _ (by rcases is with rfl | ⟨_, rfl⟩ <;> simp)]
    exact h.canceled

/-- The host answers. If the rejection is the abort and the runner looks here, it sees that.
Any other rejection is thrown at the step. -/
theorem judged_answer {s : State} (h : Judged s.trace s.aborted) {way : Way} (mid : Mid s way [])
    (step : Id) (opens : Option (Id × (Val → Prog))) (reply : Reply) :
    Judged (s.answer step opens reply).trace (s.answer step opens reply).aborted := by
  cases reply with
  | pending => exact h
  | ok v =>
    have ended : Judged (s.emit [.ended step (.ok v)]).trace s.aborted :=
      h.snoc (by simp) rfl (by simp) (by simp)
    exact Judged.adds (s := s.emit [.ended step (.ok v)]) ended
      (State.adds_answer_ok s step opens v)
  | fail e =>
    have looks := mid.canLook
    have thrown (rests : ∀ reason, s.aborted = some reason → isFree s.stack = true →
        isAbortOf e reason = false) :
        Judged ((s.emit [.ended step (.fail e)]).throw e .host).trace s.aborted := by
      refine h.rejected step (.inr ⟨s.fresh, rfl⟩) ?_
      unfold isDue
      dsimp only
      rw [h.canceled, looks]
      cases aborted : s.aborted with
      | none => simp
      | some reason =>
        cases free : isFree s.stack with
        | false => simp
        | true => simp [← isAbortOf_eq, rests reason aborted free]
    unfold State.answer
    dsimp only
    split
    · rename_i reason aborted free
      replace aborted : s.aborted = some reason := aborted
      replace free : isFree s.stack = true := free
      split
      · rename_i abort
        unfold State.look
        rw [show (s.emit [.ended step (.fail e)]).aborted = some reason from aborted,
          show isFree (s.emit [.ended step (.fail e)]).stack = true from free]
        refine h.rejected step (.inl rfl) ?_
        unfold isDue
        dsimp only
        rw [h.canceled, looks, aborted, free]
        simp [← isAbortOf_eq, abort]
      · rename_i other
        refine Judged.adds (s := (s.emit [.ended step (.fail e)]).throw e .host) (thrown ?_)
          (State.adds_look _ _)
        intro reason' same _
        obtain rfl := Option.some.inj (aborted.symm.trans same)
        simpa using other
    · rename_i none_
      exact thrown fun reason aborted free => absurd free (none_ reason aborted)

theorem judged_hear {s : State} (h : Judged s.trace s.aborted) (cancel : Option Err) :
    Judged (s.hear cancel).trace (s.hear cancel).aborted := by
  unfold State.hear
  split
  · rename_i reason none_
    refine ⟨?_, ?_, ?_⟩
    · show follow _ (s.trace ++ [_]) = true
      rw [follow_snoc (fun before e _ => isToldApart before e), h.right]
      exact apart (isThrown_of_calm h.calm (by simp)) rfl
    · show (read (s.trace ++ [_])).isCalm
      rw [read_snoc]; exact h.calm
    · show (read (s.trace ++ [_])).canceled = some reason
      rw [read_snoc]
      show ((read s.trace).canceled <|> some reason) = some reason
      rw [h.canceled, none_]; rfl
  · exact h

/-- The whole run ends with what was on its way. -/
theorem judged_settle {s : State} {o : Out} (h : Judged s.trace s.aborted) (inStep : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = []) :
    Judged (s.settle o).trace (s.settle o).aborted := by
  unfold State.settle
  refine h.snoc (by simp) ?_ (by simp) (by simp)
  show isExit (read s.trace).reachEnd _ = true
  have open_ {way : Way} {numbers : List Nat} (mid : Mid s way numbers) :
      (read s.trace).reachEnd = read s.trace := by
    have layers : (read s.trace).layers = [] := by simpa [stack, layersOf] using mid.at_.2
    exact reachEnd_of_open (by simp [layers]) (.inr (by simp [layers]))
  cases o with
  | value v =>
    rcases (by simpa [InStep, mode] using inStep : (Mid s .runs [] ∧ _) ∨ _) with
      ⟨mid, _⟩ | ⟨_, _, no, _⟩
    · simp [isExit, open_ mid, mid.at_.1]
    · simp [stack] at no
  | thrown no e =>
    have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
    rw [open_ mid]
    cases aborted : s.aborted with
    | none => simp [isExit, Now.exit, mid.at_.1, mid.canceled, aborted]
    | some reason =>
      cases abort : isAbortOf e reason <;>
        simp [isExit, Now.exit, mid.at_.1, mid.canceled, aborted, ← isAbortOf_eq, abort]
  | leave x =>
    have leaving : Leaving s x := by simpa [InStep, mode] using inStep
    cases x <;> simp [isExit, leaving.leaves.1, Now.exit]

theorem judged_begin {s : State} (h : Judged s.trace s.aborted) (breaks : Option Err)
    (p : Prog) : Judged (s.begin breaks p).trace (s.begin breaks p).aborted := by
  by_cases code : ∃ label, p = .code label
  · obtain ⟨label, rfl⟩ := code
    exact h.snoc (e := .code label) (by simp) rfl (by simp) (by simp)
  · exact h.adds (State.adds_begin s breaks fun label is => code ⟨label, is⟩)

theorem judged_step {s : State} (h : Judged s.trace s.aborted) (inStep : InStep s) (i : Input) :
    Judged (step i s).trace (step i s).aborted := by
  have heard := judged_hear h i.cancel
  obtain ⟨mode_, stack_, _⟩ := State.hear_same s i.cancel
  unfold step
  split
  · exact h
  · split
    · exact heard.adds (State.adds_look _ _)
    · exact h.inner (e := .start) rfl
  · exact judged_begin heard _ _
  · rename_i id opens mode
    unfold InStep at inStep
    rw [mode] at inStep
    exact judged_answer heard (State.mid_hear inStep.1 _) _ _ _
  · rename_i o mode
    dsimp only
    split
    · rename_i stack
      exact judged_settle heard (State.inStep_hear inStep (by simp [mode]) _)
        (mode_.trans mode) stack
    · rename_i f k _
      exact Judged.adds (s := { s.hear i.cancel with stack := k }) heard (State.adds_pass _ _ _)

theorem judged_run (p : Prog) (world : List Input) :
    Judged (run p world).trace (run p world).aborted := by
  suffices ∀ (world : List Input) (s : State), Judged s.trace s.aborted → InStep s →
      Judged (world.foldl (fun s i => step i s) s).trace
        (world.foldl (fun s i => step i s) s).aborted from
    this world (start p) ⟨rfl, by simp [Now.isCalm, read, start], rfl⟩ (inStep_run p [])
  intro world
  induction world with
  | nil => exact fun _ h _ => h
  | cons i world ih =>
    exact fun s h inStep => ih _ (judged_step h inStep i) (inStep_step inStep i)

/-- C5. A rejection is thrown at its step unless it is the abort and the runner looks there. The
exit is what was on its way at the end. A program that returned is `Done` with its value, unless an
exit had already closed the whole program and JavaScript replaced that close. -/
theorem exitIsRight_always : C5 :=
  have parts (p : Prog) (world : List Input) :=
    (follow_isToldApart _).mp (judged_run p world).right
  ⟨fun p world => (parts p world).1, fun p world => (parts p world).2, endsWithValue_always⟩

end Cringle.Tracked
