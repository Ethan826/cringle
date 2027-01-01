import CzeroSteps
/-! `stop` fits: it is over in one step. -/
namespace Cringle.Tracked.Meaning

theorem loud_refusal (t : State) (x : Exit) (e : Err) : Loud t (refusal t x e) :=
  .of (.raised t.fresh e .library) (fun _ h => by cases h)
    (pre_note ({ t with fresh := t.fresh + 1 }.emit [.raised t.fresh e .library]) [(t.fresh, e)])

/-- The recoveries that take this stop. -/
def stopWant (s : Stop) : Frame → Bool
  | .recover _ selects _ => selects s ≠ .passes
  | _ => false

theorem stopWant_wants (s : Stop) : WantsStop s (stopWant s) :=
  ⟨fun _ _ _ => rfl, fun f h => by cases f <;> first | rfl | exact absurd rfl (h _ _ _)⟩

/-- What the machine does with a stop, said with the reader's answer. -/
def stopEnds (t : State) (s : Stop) : Taker → State
  | .forbidden x => refusal t x .refused
  | .nobody => t.throw .stopInCleanup .library
  | .wholeRun => (t.emit [.stopped s none]).leave (.stop s none)
  | .recovery id => (t.emit [.stopped s (some id)]).leave (.stop s (some id))

theorem stop_sought (t : State) (s : Stop) : ∃ sought,
    sought = seek (stopWant s) false none t.stack ∧
    t.stop s = match sought with
      | .refused x => t.refuse x
      | .found (.recover id ..) false =>
        (t.emit [.stopped s (some id)]).leave (.stop s (some id))
      | .nothing false => (t.emit [.stopped s none]).leave (.stop s none)
      | _ => t.throw .stopInCleanup .library := ⟨_, rfl, rfl⟩

theorem stop_taker {t : State} {s : Stop} {a : Taker}
    (same : SameTaker (seek (stopWant s) false none t.stack) a) :
    t.stop s = stopEnds t s a := by
  obtain ⟨sought, e, h⟩ := stop_sought t s
  rw [h]
  rw [← e] at same
  rcases sought with ⟨f, _ | _⟩ | _ | ⟨_ | _⟩ <;> cases a <;>
    first
      | exact False.elim same
      | (cases same; rfl)
      | rfl
      | (cases f <;> first | exact False.elim same | (cases same; rfl) | rfl)

theorem loud_stop (t : State) (s : Stop) : Loud t (t.stop s) := by
  obtain ⟨sought, _, h⟩ := stop_sought t s
  rw [h]
  split
  · exact loud_refusal t _ .refused
  · exact ⟨_, [], rfl, fun _ h => by cases h⟩
  · exact ⟨_, [], rfl, fun _ h => by cases h⟩
  · exact ⟨_, [], rfl, fun _ h => by cases h⟩

theorem takerOf_forbids {s : Stop} {x : Exit} : ∀ {a : List Around},
    takerOf s a = .forbidden x → forbids a = some x
  | [], h => by cases h
  | .closing _ :: _, h => by cases h; rfl
  | .cleanup :: _, h => by cases h
  | .handler .. :: rest, h => takerOf_forbids (a := rest) h
  | .scope _ :: rest, h => takerOf_forbids (a := rest) h
  | .recovery _ selects :: rest, h => by
    unfold takerOf at h
    split at h
    · exact takerOf_forbids (a := rest) h
    · cases h

theorem takerOf_whole {s : Stop} (x : Exit) : ∀ {a : List Around},
    takerOf s a = .wholeRun → Allows a x
  | [], _ => trivial
  | .closing _ :: _, h => by cases h
  | .cleanup :: _, h => by cases h
  | .handler .. :: rest, h => takerOf_whole x (a := rest) h
  | .scope _ :: rest, h => takerOf_whole x (a := rest) h
  | .recovery _ selects :: rest, h => by
    unfold takerOf at h
    split at h
    · exact .inr (takerOf_whole x (a := rest) h)
    · cases h

theorem takerOf_recovery {s : Stop} {id : Id} : ∀ {a : List Around},
    takerOf s a = .recovery id → Allows a (.stop s (some id))
  | [], h => by cases h
  | .closing _ :: _, h => by cases h
  | .cleanup :: _, h => by cases h
  | .handler .. :: rest, h => takerOf_recovery (a := rest) h
  | .scope _ :: rest, h => takerOf_recovery (a := rest) h
  | .recovery _ selects :: rest, h => by
    unfold takerOf at h
    split at h
    · exact .inr (takerOf_recovery (a := rest) h)
    · cases h; exact .inl ⟨s, rfl⟩

/-- A step that records one event and leaves. -/
theorem Turn.leaves_stop {whole : Trace} {page : Page} {t : State} {k : Stack}
    {around : List Around} (h : Syncs whole page t k around) {e : Event} {x : Exit}
    (allows : Allows (surrounds page.replaced around) x)
    (pre : (t.emit [e]).trace <+: whole) :
    Turn whole page k around (atOnce e >>= fun _ => pure (.leave x)) ((t.emit [e]).leave x) := by
  obtain ⟨q, read, s, rep, _⟩ := h.emit pre
  exact ⟨.leave x, q, by rw [bind_ok read]; rfl, rfl, s.mode _, rep,
    fun y e => by cases e; rw [rep]; exact allows⟩

theorem stopFits : StopFits := by
  intro s
  refine next_turn (fun _ now => match takerOf s now with
      | .forbidden x => refuse x .refused
      | .nobody => throws .stopInCleanup .library
      | .wholeRun => atOnce (.stopped s none) >>= fun _ => pure (.leave (.stop s none))
      | .recovery id => atOnce (.stopped s (some id)) >>= fun _ =>
        pure (.leave (.stop s (some id))))
    (fun _ => by rw [reads]; rfl) (fun t _ => loud_stop t s) ?_
  intro whole page t k around b syncs pre
  have ends : t.begin b (.stop s) = stopEnds t s _ := stop_taker (syncs.taker (stopWant_wants s))
  rw [ends] at pre ⊢
  cases a : takerOf s (surrounds page.replaced around) with
  | forbidden x => rw [a] at pre; exact Turn.refuse syncs (takerOf_forbids a) pre
  | nobody => rw [a] at pre; exact Turn.throws syncs pre
  | wholeRun => rw [a] at pre; exact Turn.leaves_stop syncs (takerOf_whole _ a) pre
  | recovery id => rw [a] at pre; exact Turn.leaves_stop syncs (takerOf_recovery a) pre


end Cringle.Tracked.Meaning
