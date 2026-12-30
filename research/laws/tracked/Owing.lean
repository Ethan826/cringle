import NumbersUsed
import ChecksAhead
/-! How to prove a check that looks at the events that follow.

A trace may stop before the event that a check waits for, so the check of a trace is no longer
the check of its last event. `Owes check t may` says that `t` passes the check, now and with any
later events that `may` allows. A trace with nothing outstanding allows all of them. After an
event that has to be followed by another, `may` says which one. -/
namespace Cringle.Tracked

/-- A question about one event, what came before it, and what follows it. -/
abbrev Check := Trace → Event → Trace → Bool

/-- The trace passes the check, whichever of the allowed events follow. -/
def Owes (check : Check) (t : Trace) (may : Trace → Prop) : Prop :=
  ∀ more, may more → ∀ past e future, t = past ++ e :: future →
    check past e (future ++ more) = true

/-- The trace passes the check, whatever follows. -/
def Fine (check : Check) (t : Trace) : Prop := Owes check t fun _ => True

namespace Owes

variable {check : Check} {t : Trace} {may may' : Trace → Prop}

theorem nil : Owes check [] may := by
  intro _ _ past _ _ split
  simp at split

theorem weaken (h : Owes check t may) (less : ∀ more, may' more → may more) :
    Owes check t may' := fun more allowed => h more (less more allowed)

/-- One more event. It has to be allowed, and has to pass the check itself. -/
theorem snoc (h : Owes check t may) {e : Event} (goes : ∀ more, may' more → may (e :: more))
    (passes : ∀ more, may' more → check t e more = true) : Owes check (t ++ [e]) may' := by
  intro more allowed past e' future split
  rcases List.eq_nil_or_concat future with rfl | ⟨future, last, rfl⟩
  · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
    obtain rfl := List.singleton_inj.mp same
    exact passes more allowed
  · have whole : t ++ [e] = (past ++ e' :: future) ++ [last] := by simpa using split
    obtain ⟨before, same⟩ := List.append_inj' whole rfl
    obtain rfl := List.singleton_inj.mp same
    have := h (e :: more) (goes more allowed) past e' future before
    simpa using this

end Owes

theorem Fine.owes {check : Check} {t : Trace} (h : Fine check t) (may : Trace → Prop) :
    Owes check t may := h.weaken fun _ _ => trivial

theorem Fine.snoc {check : Check} {t : Trace} (h : Fine check t) {e : Event}
    (passes : ∀ more, check t e more = true) : Fine check (t ++ [e]) :=
  Owes.snoc h (fun _ _ => trivial) fun more _ => passes more

/-- If the trace may stop here, it passes the check as it stands. -/
theorem Owes.now {check : Check} {t : Trace} {may : Trace → Prop} (h : Owes check t may)
    (stops : may []) : ∀ past e future, t = past ++ e :: future → check past e future = true := by
  intro past e future split
  simpa using h [] stops past e future split

/-- A check that follows the reader is a question about each place in the trace. -/
theorem follow_iff (check : Now → Event → Now → Trace → Bool) (t : Trace) :
    follow check t = true ↔ ∀ past e future, t = past ++ e :: future →
      check ((read past).before e) e ((read past).react e) future = true := by
  suffices ∀ now : Now, follow check t now = true ↔
      ∀ past e future, t = past ++ e :: future →
        check ((past.foldl Now.react now).before e) e ((past.foldl Now.react now).react e)
          future = true from this {}
  induction t with
  | nil => simp [follow]
  | cons first rest ih =>
    intro now
    show (check (now.before first) first (now.react first) rest &&
      follow check rest (now.react first)) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨top, later⟩ past e future split
      cases past with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj split
        exact top
      | cons _ past =>
        obtain ⟨rfl, below⟩ := List.cons.inj split
        exact later past e future below
    · intro all
      exact ⟨all [] first rest rfl, fun past e future split =>
        all (first :: past) e future (by rw [split]; rfl)⟩

end Cringle.Tracked
