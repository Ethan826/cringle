import CzeroHost
/-! `acquire` and `finalizer` fit. Both look for the nearest scope first. -/
namespace Cringle.Tracked.Meaning

def scopeWant : Frame → Bool
  | .guard _ .scope _ => true
  | _ => false

theorem scopeWant_wants : WantsScope scopeWant := by
  refine ⟨fun _ _ => rfl, fun f h => ?_⟩
  each_frame f <;> first | rfl | exact absurd rfl (h _ _)

theorem reserve_sought (t : State) (next : Id → State) : ∃ sought,
    sought = seek scopeWant false none t.stack ∧
    t.reserve next = match sought with
      | .refused x => t.refuse x
      | .found (.guard id ..) _ => next id
      | _ => t.unanswered := ⟨_, rfl, rfl⟩

theorem loud_unanswered (t : State) : Loud t t.unanswered := by
  unfold State.unanswered
  split
  · exact loud_start t _ _ _
  · exact ⟨_, [], rfl, fun _ h => by cases h⟩

theorem loud_reserve (t : State) {next : Id → State} (h : ∀ id, Loud t (next id)) :
    Loud t (t.reserve next) := by
  obtain ⟨sought, _, e⟩ := reserve_sought t next
  rw [e]
  split
  · exact loud_refusal t _ .refused
  · exact h _
  · exact loud_unanswered t

theorem scopeOf_forbids {x : Exit} : ∀ {a : List Around},
    scopeOf false a = .forbidden x → forbids a = some x
  | [], h => by cases h
  | .closing _ :: _, h => by cases h; rfl
  | .cleanup :: rest, h => by
    have never : ∀ a : List Around, scopeOf true a ≠ .forbidden x := by
      intro a
      induction a with
      | nil => intro h; cases h
      | cons f a ih => cases f <;> first | exact ih | (intro h; cases h)
    exact absurd h (never rest)
  | .handler .. :: rest, h => scopeOf_forbids (a := rest) h
  | .scope _ :: _, h => by cases h
  | .recovery .. :: rest, h => scopeOf_forbids (a := rest) h

/-- What the reader does where a scope is needed. -/
def needsScope (found : Id → Read Out) (around now : List Around) : Read Out :=
  match scopeOf false now with
  | .forbidden x => refuse x .refused
  | .nobody => unanswered around
  | .found scope => found scope

theorem Turn.reserve {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}
    (h : Syncs whole page t k around) {next : Id → State} {found : Id → Read Out}
    (distinct : Distinct (namesIn t.stack) t.fresh) (pre : (t.reserve next).trace <+: whole)
    (goes : ∀ id, id < t.fresh → (next id).trace <+: whole →
      Turn whole page k around (found id) (next id) ∨
        Waits whole page k around (found id) (next id)) :
    Turn whole page k around (needsScope found around (surrounds page.replaced around))
        (t.reserve next) ∨
      Waits whole page k around (needsScope found around (surrounds page.replaced around))
        (t.reserve next) := by
  have same := h.scope scopeWant_wants
  obtain ⟨sought, e, m⟩ := reserve_sought t next
  rw [← e] at same
  rw [m] at pre ⊢
  unfold needsScope
  cases a : scopeOf false (surrounds page.replaced around) with
  | forbidden x =>
    rw [a] at same
    rcases sought with ⟨f, _⟩ | _ | _
    · cases f <;> exact False.elim same
    · cases same
      exact .inl (Turn.refuse h (scopeOf_forbids a) pre)
    · exact False.elim same
  | nobody =>
    rw [a] at same
    rcases sought with ⟨f, _⟩ | _ | _
    · cases f <;> exact False.elim same
    · exact False.elim same
    · exact .inl (Turn.unanswered h pre)
  | found id =>
    rw [a] at same
    rcases sought with ⟨f, _⟩ | _ | _
    · cases f <;> first | exact False.elim same | skip
      obtain ⟨rfl, mem⟩ := same
      exact goes _ (distinct.used _ mem) pre
    · exact False.elim same
    · exact False.elim same

theorem acquireFits : AcquireFits := fun release =>
  next_ends (fun around => needsScope (fun scope => host around (some (scope, release))) around)
    (fun _ => by rw [reads]; rfl)
    (fun t b => loud_reserve t fun _ => loud_start t b _ .runner)
    fun _ _ _ _ _ _ syncs distinct pre => Turn.reserve syncs distinct pre fun _ used pre =>
      Turn.host syncs (fun _ _ e => by cases e; exact used) pre

theorem finalizerFits : FinalizerFits := by
  intro cleanup
  refine next_ends (needsScope fun scope => number >>= fun id => atOnce (.owned id scope) >>=
      fun _ => (modify fun page : Page =>
        { page with owed := (scope, id, cleanup) :: page.owed } : Read Unit) >>=
      fun _ => pure (.value 0)) (fun _ => by rw [reads]; rfl)
    (fun t _ => loud_reserve t fun _ => ⟨_, [], rfl, fun _ h => by cases h⟩) ?_
  intro whole page t k around _ syncs distinct pre
  refine Turn.reserve syncs distinct pre fun scope used pre => .inl ?_
  obtain ⟨q, read, s, rep, _⟩ := syncs.number
  obtain ⟨q2, read2, s2, rep2, _⟩ := s.emit (e := .owned t.fresh scope) pre
  have s3 := s2.own (resource := t.fresh) (cleanup := cleanup) (Nat.lt_succ_of_lt used)
  exact ⟨.value 0, { q2 with owed := (scope, t.fresh, cleanup) :: q2.owed },
    by rw [bind_ok read, bind_ok read2]; rfl, rfl, s3.mode _, rep2.trans rep,
    fun _ e => by cases e⟩


end Cringle.Tracked.Meaning
