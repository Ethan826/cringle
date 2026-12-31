import ClaimsOfExits
import ClosesQuietly
/-! When a trace may grow, for a claim that looks ahead.

C3 asks at each checkpoint what the next event is, so a trace that ends with a checkpoint may
be wrong until one more event has come. `Calm` says that a trace is right as it stands, and that
no step is under way. This file says which events may follow a calm trace: any plain event, a
cancellation, a look while code runs, a checkpoint after which the runner need not look, or a
checkpoint with the look right after it.
It knows events and the reader, but no rule of the machine. -/
namespace Cringle.Tracked

/-- The runner has to look now, if this is a checkpoint. C3 has the same words. -/
def mustLook (now : Now) : Bool :=
  now.canceled.isSome && canLook now.layers && !(now.way matches .leaves _)

/-- What `stopsWhenCanceled` asks at one event, but for the part that `closesQuietly_once_seen`
proves. -/
def looksWhenDue (before : Now) (e : Event) (after : Now) (future : Trace) : Bool :=
  match e with
  | .began _ _ shielded => !mustLook before && shielded = !canLook before.layers
  | .raised _ _ .runner | .raised _ _ .unanswered => before.canceled.isNone
  | .cancel _ => before.way = .runs || future.head? ≠ some .seen
  | _ => !(isCheckpoint e && mustLook after) || (afterRecords e future).head? = some .seen

/-- If the caller cancels before the run, the runner looks at once. -/
def startsWell : Trace → Bool
  | .cancel _ :: rest => rest.head? = some .seen
  | _ => true

theorem stopsWhenCanceled_iff (t : Trace) : stopsWhenCanceled .byPlainFinally t = true ↔
    startsWell t = true ∧
      follow (fun before e _ _ => !before.seen || runsOnlyOpenCode .byPlainFinally before e) t
        = true ∧ follow looksWhenDue t = true := by
  rw [← Bool.and_eq_true, ← follow_and, ← Bool.and_eq_true]
  rfl

/-- The look comes while code runs, or right after a checkpoint or its record. -/
def isTimely (past : Trace) (e : Event) : Bool :=
  let isAfterCheckpoint := match past.reverse with
    | last :: earlier => isCheckpoint last || earlier.head?.any fun checkpoint =>
        isCheckpoint checkpoint && afterRecords checkpoint [last] = []
    | [] => false
  e ≠ .seen || (read past).way = .runs || isAfterCheckpoint

/-- While a step is under way, only its end or a cancellation may come. -/
def isAwaited (before : Now) (e : Event) : Bool :=
  match before.way, e with
  | .waits step, .ended step' _ => step = step'
  | .waits _, .cancel _ => true
  | .waits _, _ => false
  | _, _ => true

/-- The trace satisfies C3 as it stands, but for the part that C1b proves. -/
structure Timely (t : Trace) : Prop where
  begun : t ≠ []
  starts : startsWell t = true
  stops : follow looksWhenDue t = true
  looks : looksInTime t = true
  awaits : awaitsSteps t = true

/-- No step is under way. -/
def NoStep (t : Trace) : Prop := ∀ step, (read t).way ≠ .waits step

structure Calm (t : Trace) : Prop extends Timely t where
  idle : NoStep t

/-! ## One more event for each part -/

theorem read_snoc (t : Trace) (e : Event) : read (t ++ [e]) = (read t).react e :=
  read_append t [e]

theorem looksInTime_snoc (t : Trace) (e : Event) :
    looksInTime (t ++ [e]) = true ↔ looksInTime t = true ∧ isTimely t e = true := by
  have iff_ (t : Trace) : looksInTime t = true ↔
      ∀ past e future, t = past ++ e :: future → isTimely past e = true :=
    atEach_iff (fun past e _ => isTimely past e) t
  rw [iff_, iff_]
  constructor
  · exact fun h => ⟨fun past e' future split => h past e' (future ++ [e]) (by simp [split]),
      h t e [] rfl⟩
  · rintro ⟨h, last⟩ past e' future split
    rcases List.eq_nil_or_concat future with rfl | ⟨rest, x, rfl⟩
    · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
      obtain rfl := (List.cons.inj same).1
      exact last
    · refine h past e' rest ?_
      have : t ++ [e] = (past ++ e' :: rest) ++ [x] := by simpa using split
      exact (List.append_inj' this rfl).1

theorem awaitsSteps_snoc (t : Trace) (e : Event) :
    awaitsSteps (t ++ [e]) = (awaitsSteps t && isAwaited ((read t).before e) e) :=
  follow_snoc (fun before e _ => isAwaited before e) t e

/-- What came next stays next. Only a cancellation at the very end can go wrong later. -/
theorem looksWhenDue_grows {before after : Now} {e : Event} {future more : Trace}
    (h : looksWhenDue before e after future = true)
    (last : future = [] → more.head? = some .seen → (∃ reason, e = .cancel reason) →
      before.way = .runs) : looksWhenDue before e after (future ++ more) = true := by
  cases future with
  | nil =>
    cases e with
    | cancel reason =>
      by_cases seen : more.head? = some .seen
      · simp [looksWhenDue, last rfl seen ⟨_, rfl⟩]
      · simp [looksWhenDue, seen]
    | raised no e by_ => cases by_ <;> simp_all [looksWhenDue, isCheckpoint]
    | began => exact h
    | ended step reply => cases reply <;> simp_all [looksWhenDue, afterRecords]
    | _ => simp_all [looksWhenDue, afterRecords]
  | cons f rest =>
    cases e with
    | ended step reply =>
      cases reply <;> cases f <;>
        simp_all [looksWhenDue, afterRecords] <;> cases rest <;> simp_all
    | closed id =>
      cases f with
      | raised no e by_ =>
        cases by_ <;> simp_all [looksWhenDue, afterRecords] <;> cases rest <;> simp_all
      | _ => simp_all [looksWhenDue, afterRecords]
    | raised no e by_ => cases by_ <;> simp_all [looksWhenDue, isCheckpoint]
    | _ => simp_all [looksWhenDue, afterRecords]

theorem follow_looks_append {t more : Trace} (h : follow looksWhenDue t = true)
    (next : follow looksWhenDue more (read t) = true)
    (seen : more.head? = some .seen → (read t).way = .runs) :
    follow looksWhenDue (t ++ more) = true := by
  suffices ∀ now : Now, follow looksWhenDue t now = true →
      follow looksWhenDue more (t.foldl Now.react now) = true →
      (more.head? = some .seen → (t.foldl Now.react now).way = .runs) →
      follow looksWhenDue (t ++ more) now = true from this {} h next seen
  clear h next seen
  induction t with
  | nil => exact fun _ _ next _ => next
  | cons e t ih =>
    intro now h next seen
    simp only [List.cons_append, follow, Bool.and_eq_true] at h ⊢
    refine ⟨looksWhenDue_grows h.1 ?_, ih _ h.2 next seen⟩
    rintro rfl head ⟨reason, rfl⟩
    exact seen head

theorem startsWell_append {t : Trace} (more : Trace) (begun : t ≠ [])
    (h : startsWell t = true) : startsWell (t ++ more) = true := by
  cases t with
  | nil => exact absurd rfl begun
  | cons e t =>
    cases e <;> first | rfl | (cases t <;> simp_all [startsWell])

/-! ## No step starts by itself -/

theorem reachEnd_noStep {now : Now} (h : ∀ step, now.way ≠ .waits step) :
    ∀ step, now.reachEnd.way ≠ .waits step := by
  intro step
  unfold Now.reachEnd
  dsimp only
  split <;> (try dsimp only) <;> (try split) <;> (try split) <;> simp_all

theorem after_noStep (out : Out) (step : Id) : Way.after out ≠ .waits step := by
  cases out <;> simp [Way.after]

theorem run_noStep (now : Now) (step : Id) : now.run.way ≠ .waits step := by
  unfold Now.run
  split <;> simp

theorem throw_noStep (now : Now) (no : Nat) (e : Err) (by_ : By) (step : Id) :
    (now.throw no e by_).way ≠ .waits step := by
  unfold Now.throw
  split <;> (try split) <;> simp

theorem leave_noStep {now : Now} (how : Ending) (h : ∀ step, now.way ≠ .waits step) :
    ∀ step, (now.leave how).way ≠ .waits step := by
  intro step
  unfold Now.leave
  split
  · dsimp only; split <;> simp_all
  · split <;> simp_all [after_noStep, Now.forget]
  · simp
  · exact after_noStep _ _
  · exact h step

/-- Only `began` puts a step under way. -/
theorem react_noStep {now : Now} {e : Event} (h : ∀ step, now.way ≠ .waits step)
    (starts : ∀ step opens shielded, e ≠ .began step opens shielded) :
    ∀ step, (now.react e).way ≠ .waits step := by
  intro step
  have reached := reachEnd_noStep h
  cases e with
  | began => exact absurd rfl (starts _ _ _)
  | left => exact leave_noStep _ reached step
  | raised => exact throw_noStep _ _ _ _ _
  | enter | asked => exact run_noStep now step
  | code => exact run_noStep now step
  | ended id reply => cases reply <;> simp [Now.react, Now.before, Now.next]
  | seen =>
    simp only [Now.react, Now.before, Now.next, Now.look]
    split <;> simp_all [Now.forget]
  | noticed no =>
    simp only [Now.react, Now.before, Now.next, Now.notice]
    split <;> simp_all
  | settled | answered => exact reached step
  | start | owned | cancel => exact h step
  | _ => simp [Now.react, Now.before, Now.next, Now.forget]

/-! ## What may follow a calm trace -/

/-- An event for which `looksWhenDue` and `isTimely` ask nothing. -/
def isPlain : Event → Bool
  | .seen | .began .. | .cancel _ | .raised _ _ .runner | .raised _ _ .unanswered => false
  | e => !isCheckpoint e

theorem isAwaited_of_noStep {now : Now} (h : ∀ step, now.way ≠ .waits step) (e : Event) :
    isAwaited now e = true := by
  unfold isAwaited
  split <;> simp_all

theorem before_noStep {now : Now} (h : ∀ step, now.way ≠ .waits step) (e : Event) :
    ∀ step, (now.before e).way ≠ .waits step := by
  cases e <;> first | exact h | exact reachEnd_noStep h

/-- Either no step is under way, or this event ends the one that is. -/
def Awaited (t : Trace) (e : Event) : Prop :=
  NoStep t ∨ ∃ step reply, (read t).way = .waits step ∧ e = .ended step reply

theorem Awaited.isAwaited {t : Trace} {e : Event} (h : Awaited t e) :
    isAwaited ((read t).before e) e = true := by
  rcases h with idle | ⟨step, reply, way, rfl⟩
  · exact isAwaited_of_noStep (before_noStep idle e) e
  · simp [Tracked.isAwaited, Now.before, way]

theorem Awaited.react {t : Trace} {e : Event} (h : Awaited t e)
    (starts : ∀ step opens shielded, e ≠ .began step opens shielded) : NoStep (t ++ [e]) := by
  unfold NoStep
  rw [read_snoc]
  rcases h with idle | ⟨step, reply, way, rfl⟩
  · exact react_noStep idle starts
  · cases reply <;> simp [Now.react, Now.before, Now.next]

/-- A trace goes on with one event that passes each part of the check. A look comes while code
runs. -/
theorem Timely.snoc {t : Trace} {e : Event} (h : Timely t)
    (due : looksWhenDue ((read t).before e) e ((read t).react e) [] = true)
    (timely : isTimely t e = true) (awaited : isAwaited ((read t).before e) e = true)
    (seen : e = .seen → (read t).way = .runs) : Timely (t ++ [e]) where
  begun := by simp
  starts := startsWell_append _ h.begun h.starts
  stops := follow_looks_append h.stops (Bool.and_eq_true_iff.mpr ⟨due, rfl⟩)
    fun head => seen (by simpa using head)
  looks := (looksInTime_snoc t e).mpr ⟨h.looks, timely⟩
  awaits := by rw [awaitsSteps_snoc, h.awaits, awaited]; rfl

theorem Calm.plain {t : Trace} {e : Event} (h : Calm t) (plain : isPlain e = true) :
    Calm (t ++ [e]) := by
  have awaited : Awaited t e := .inl h.idle
  refine ⟨h.toTimely.snoc ?_ ?_ awaited.isAwaited ?_, awaited.react ?_⟩
  · cases e with
    | raised no e by_ => cases by_ <;> first | rfl | simp [isPlain] at plain
    | _ => simp_all [isPlain, looksWhenDue]
  · cases e <;> first | exact absurd plain Bool.false_ne_true | simp [isTimely]
  · rintro rfl
    exact absurd plain Bool.false_ne_true
  · rintro _ _ _ rfl
    exact absurd plain Bool.false_ne_true

/-- A cancellation may arrive at any moment, also while a step is under way. -/
theorem Timely.cancel {t : Trace} (h : Timely t) (reason : Err) :
    Timely (t ++ [.cancel reason]) := by
  refine h.snoc (by simp [looksWhenDue]) (by simp [isTimely]) ?_ (by simp)
  simp only [isAwaited, Now.before]
  split <;> simp_all

theorem Calm.cancel {t : Trace} (h : Calm t) (reason : Err) : Calm (t ++ [.cancel reason]) :=
  ⟨h.toTimely.cancel reason, Awaited.react (.inl h.idle) (by simp)⟩

/-- The runner may look while code runs. -/
theorem Calm.look {t : Trace} (h : Calm t) (runs : (read t).way = .runs) :
    Calm (t ++ [.seen]) :=
  ⟨h.toTimely.snoc (by simp [looksWhenDue, isCheckpoint]) (by simp [isTimely, runs])
    (Awaited.isAwaited (.inl h.idle)) fun _ => runs, Awaited.react (.inl h.idle) (by simp)⟩

theorem checkpoint_isEvent {c : Event} (is : isCheckpoint c = true) :
    c ≠ .seen ∧ ∀ step opens shielded, c ≠ .began step opens shielded := by
  constructor
  · rintro rfl; exact absurd is Bool.false_ne_true
  · rintro _ _ _ rfl; exact absurd is Bool.false_ne_true

/-- After a checkpoint where the runner need not look, the trace is calm again. -/
theorem Timely.checkpoint {t : Trace} {c : Event} (h : Timely t) (awaited : Awaited t c)
    (is : isCheckpoint c = true) (free : mustLook (read (t ++ [c])) = false) :
    Calm (t ++ [c]) := by
  obtain ⟨other, starts⟩ := checkpoint_isEvent is
  rw [read_snoc] at free
  refine ⟨h.snoc ?_ (by simp [isTimely, other]) awaited.isAwaited (absurd · other),
    awaited.react starts⟩
  cases c <;> simp_all [looksWhenDue, isCheckpoint]

/-- What the runner records before it looks: nothing, or the one record of the checkpoint. -/
def Records (c : Event) (records : Trace) : Prop :=
  records = [] ∨ ∃ r, records = [r] ∧ isPlain r = true ∧ afterRecords c [r] = []

theorem afterRecords_seen {c : Event} {records : Trace} (h : Records c records) :
    afterRecords c (records ++ [.seen]) = [.seen] := by
  rcases h with rfl | ⟨r, rfl, _, only⟩
  · cases c with
    | ended step reply => cases reply <;> rfl
    | _ => rfl
  · unfold afterRecords at only ⊢
    split at only <;> simp_all

/-- After a checkpoint and what is recorded with it, the runner may look. -/
theorem Timely.looked {t : Trace} {c : Event} {records : Trace} (h : Timely t)
    (awaited : Awaited t c) (is : isCheckpoint c = true) (only : Records c records) :
    Calm (t ++ c :: records ++ [.seen]) := by
  obtain ⟨other, starts⟩ := checkpoint_isEvent is
  have idle := awaited.react starts
  have stops :
      looksWhenDue ((read t).before c) c ((read t).react c) (records ++ [.seen]) = true := by
    have := afterRecords_seen only
    cases c <;> simp_all [looksWhenDue, isCheckpoint]
  have look (before after : Now) : looksWhenDue before .seen after [] = true := by
    simp [looksWhenDue, isCheckpoint]
  have starts_ := startsWell_append (c :: records ++ [.seen]) h.begun h.starts
  have looks := (looksInTime_snoc t c).mpr ⟨h.looks, by simp [isTimely, other]⟩
  have awaits : awaitsSteps (t ++ [c]) = true := by
    rw [awaitsSteps_snoc, h.awaits, awaited.isAwaited]; rfl
  rcases only with rfl | ⟨r, rfl, plain, record⟩
  · refine ⟨⟨by simp, by simpa using starts_, ?_, ?_, ?_⟩, Awaited.react (.inl idle) (by simp)⟩
    · rw [List.append_assoc]
      refine follow_looks_append h.stops ?_ (by simp [other])
      simp only [List.cons_append, List.nil_append, follow, look, Bool.and_true]
      exact stops
    · exact (looksInTime_snoc _ _).mpr ⟨looks, by simp [isTimely, is]⟩
    · rw [awaitsSteps_snoc, awaits, Awaited.isAwaited (.inl idle)]; rfl
  · have notSeen : r ≠ .seen := by rintro rfl; simp [isPlain] at plain
    have notBegan : ∀ step opens shielded, r ≠ .began step opens shielded := by
      rintro _ _ _ rfl; simp [isPlain] at plain
    have idle' : NoStep (t ++ [c] ++ [r]) := Awaited.react (.inl idle) notBegan
    have passes (before after : Now) (future : Trace) :
        looksWhenDue before r after future = true := by
      cases r with
      | raised no e by_ => cases by_ <;> first | rfl | simp [isPlain] at plain
      | _ => simp_all [isPlain, looksWhenDue]
    have split : t ++ c :: [r] ++ [.seen] = t ++ [c] ++ [r] ++ [.seen] := by simp
    refine ⟨⟨by simp, by simpa using starts_, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.append_assoc]
      refine follow_looks_append h.stops ?_ (by simp [other])
      simp only [List.cons_append, List.nil_append, follow, look, passes, Bool.and_true]
      exact stops
    · rw [split]
      exact (looksInTime_snoc _ _).mpr ⟨(looksInTime_snoc _ _).mpr
        ⟨looks, by simp [isTimely, notSeen]⟩, by simp [isTimely, is, record]⟩
    · rw [split, awaitsSteps_snoc, awaitsSteps_snoc, awaits,
        Awaited.isAwaited (.inl idle), Awaited.isAwaited (.inl idle')]; rfl
    · rw [split]; exact Awaited.react (.inl idle') (by simp)

/-- After a checkpoint where the runner need not look, the trace is calm with the record too. -/
theorem Timely.recorded {t : Trace} {c : Event} {records : Trace} (h : Timely t)
    (awaited : Awaited t c) (is : isCheckpoint c = true) (only : Records c records)
    (free : mustLook (read (t ++ [c])) = false) : Calm (t ++ c :: records) := by
  have calm := h.checkpoint awaited is free
  rcases only with rfl | ⟨r, rfl, plain, _⟩
  · exact calm
  · simpa using calm.plain plain

end Cringle.Tracked
