import Requirements

namespace Cringle.Program
variable {Q E A B : Type} {Answer : Q → Type}

/-- Forwarding is the default clause for requests the handler leaves open. -/
def forward (q : Q) : Program Answer E (Answer q) := .ask q done

/-- Interpret requests in the original program. Requests made by the
handler itself go to the surrounding context. -/
def handle (supply : (q : Q) → Program Answer E (Answer q)) :
    Program Answer E A → Program Answer E A
  | .done a => .done a
  | .absent => .absent
  | .failed e => .failed e
  | .ask q next => bind (supply q) (fun x => handle supply (next x))

variable (supply : (q : Q) → Program Answer E (Answer q))

theorem handle_bind (p : Program Answer E A) (k : A → Program Answer E B) :
    handle supply (bind p k) = bind (handle supply p) (handle supply ∘ k) := by
  induction p with
  | ask q next ih => simp [bind, handle, bind_assoc, ih, Function.comp_def]
  | _ => rfl

theorem handle_unused (p : Program Answer E A)
    (unused : ∀ q, may p (.request q) → supply q = forward q) :
    handle supply p = p := by
  induction p with
  | ask q next ih =>
    have same : ∀ x, handle supply (next x) = next x :=
      fun x => ih x (fun r h => unused r (.inr ⟨x, h⟩))
    rw [handle, unused q (.inl rfl)]
    simp [forward, bind, same]
  | _ => rfl

-- Keep terminal signals. Replace each permitted request with the row
-- declared by its handler, which may itself stop or issue requests.
def handledRow (r : Row Q E) (clauses : Q → Row Q E) : Row Q E :=
  fun s =>
    (match s with
     | .request _ => False
     | _ => r s) ∨
    ∃ q, r (.request q) ∧ clauses q s

theorem within_handle (p : Program Answer E A) {r : Row Q E} {clauses : Q → Row Q E}
    (hp : Within p r) (hs : ∀ q, Within (supply q) (clauses q)) :
    Within (handle supply p) (handledRow r clauses) := by
  induction p with
  | done a => exact fun _ h => False.elim h
  | absent =>
    intro s h
    change s = .missing at h
    subst s
    exact .inl (hp .missing rfl)
  | failed e =>
    intro s h
    change s = .failure e at h
    subst s
    exact .inl (hp (.failure e) rfl)
  | ask q next ih =>
    intro s h
    rw [handle, may_bind] at h
    rcases h with direct | ⟨x, _, after⟩
    · exact .inr ⟨q, hp (.request q) (.inl rfl), hs q s direct⟩
    · exact ih x (after_answer hp x) s after

/-- Every open request after handling comes from a clause for a
reachable request. This includes forwarding and possible reintroduction. -/
theorem request_origin (p : Program Answer E A) (target : Q)
    (h : may (handle supply p) (.request target)) :
    ∃ q, may p (.request q) ∧ may (supply q) (.request target) := by
  induction p with
  | ask q next ih =>
    rw [handle, may_bind] at h
    rcases h with direct | ⟨x, _, after⟩
    · exact ⟨q, .inl rfl, direct⟩
    · obtain ⟨r, hr, introduced⟩ := ih x after
      exact ⟨r, .inr ⟨x, hr⟩, introduced⟩
  | _ => simp [handle, may, Row.empty] at h

theorem eliminated (p : Program Answer E A) (target : Q)
    (safe : ∀ q, may p (.request q) → ¬ may (supply q) (.request target)) :
    ¬ may (handle supply p) (.request target) := by
  intro h
  obtain ⟨q, hq, introduced⟩ := request_origin supply p target h
  exact safe q hq introduced

end Cringle.Program
