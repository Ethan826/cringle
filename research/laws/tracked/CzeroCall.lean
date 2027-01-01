import CzeroLeaves
/-! `call` fits. Each exit that JavaScript replaced in the generator leaves a frame under it, and
the machine takes one silent step for each of these frames. -/
namespace Cringle.Tracked.Meaning

/-- What gets out of a generator in which JavaScript replaced this exit. -/
def calleeOut (replaced : Option Exit) (out : Out) : Out :=
  match replaced, out with
  | some x, .value _ => .leave x
  | _, _ => out

theorem callee_ok {inside : Read Out} {page q : Page} {out : Out}
    (h : inside { page with replaced := none } = .ok (out, q)) : callee inside page =
      .ok (calleeOut q.replaced out, { q with replaced := page.replaced <|> q.replaced }) := by
  unfold callee
  rw [bind_ok (modifyGet_eq _ page), bind_ok h]
  obtain ⟨_, _, _, _, _, _, r⟩ := q
  cases r <;> cases out <;> rfl

theorem callee_error {inside : Read Out} {page : Page} {e : Halt}
    (h : inside { page with replaced := none } = .error e) : callee inside page = .error e := by
  unfold callee
  rw [bind_ok (modifyGet_eq _ page), bind_error h]

theorem callee_stops {inside : Read Out} {page : Page}
    (h : Stops (inside { page with replaced := none })) : Stops (callee inside page) := by
  cases r : inside { page with replaced := none } with
  | error e => rw [callee_error r]; rw [r] at h; exact h
  | ok x =>
    rw [callee_ok r]
    rw [r] at h
    unfold Stops
    dsimp only
    rw [hears_replaced]
    exact h

/-- The frames that replaced exits leave under a generator. -/
def calleeStack (xs : List Exit) (k : Stack) : Stack := xs.map .closedCallee ++ k

theorem view_calleeStack (xs : List Exit) (k : Stack) :
    view none (calleeStack xs k) = view none k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem remember_calleeStack (x : Exit) (xs : List Exit) (k : Stack) :
    remember x (calleeStack xs k) = calleeStack xs (remember x k) := by
  induction xs with
  | nil => rfl
  | cons y xs ih => exact congrArg (Frame.closedCallee y :: ·) ih

/-- How the stack below a generator changes. `b` is what was replaced before it. -/
structure CalleeGrows (b r : Option Exit) (k : Stack) (xs : List Exit) (below : Stack) : Prop where
  grows : Grows b k (b <|> r) below
  none_ : r = none → xs = []
  some_ : ∀ x, r = some x → xs ≠ [] ∧ (∀ y ∈ xs, y = x) ∧ Allows (view none below) x ∧
    ∀ y, Allows (view none below) y → y = x

theorem grows_callee {id : Id} (b : Option Exit) {r r' : Option Exit} {k k' : Stack}
    (h : Grows r (.callee id :: k) r' k') (start : r = none) :
    ∃ xs below, k' = .callee id :: calleeStack xs below ∧ CalleeGrows b r' k xs below := by
  generalize e : Frame.callee id :: k = whole at h
  induction h with
  | same =>
    subst start
    refine ⟨[], k, e.symm, ?_, fun _ => rfl, fun _ h => by cases h⟩
    cases b <;> exact .same
  | @more r0 _ x _ allows ih =>
    obtain ⟨xs, below, rfl, grown, no, yes⟩ := ih
    have allows : Allows (view none below) x := by
      rw [← view_calleeStack xs]
      exact allows
    have only (y : Exit) (h : Allows (view none (remember x below)) y) : y = x :=
      view_remember_head allows h
    refine ⟨x :: xs, remember x below, ?_, ?_, ?_, ?_⟩
    · exact congrArg (fun k => Frame.callee id :: .closedCallee x :: k)
        (remember_calleeStack x xs _)
    · have next := Grows.more grown allows
      cases b <;> cases r0 <;> exact next
    · intro h
      cases r0 <;> cases h
    · intro y h
      cases r0 with
      | none =>
        cases h
        rw [no rfl]
        exact ⟨by simp, by simp, allows_remember allows, only⟩
      | some z =>
        cases h
        obtain ⟨_, all, _, one⟩ := yes y rfl
        cases one x allows
        refine ⟨by simp, ?_, allows_remember allows, only⟩
        intro w m
        rcases List.mem_cons.mp m with rfl | m
        · rfl
        · exact all w m

/-- The machine takes the outcome through the frames that replaced exits left. -/
theorem callee_steps {page : Page} {around : List Around} {below : Stack} (r : Option Exit)
    (xs : List Exit) : ∀ {s : State} {is : List Input} {o : Out}, s.mode = .out o →
      (∀ y ∈ xs, r = some y) → (xs = [] → calleeOut r o = o) →
      Fits page s is (calleeStack xs below) around →
      (hears page).left = [] ∨ ∃ s' is', (∃ used, is = used ++ is' ∧ s' = after s used) ∧
        s'.mode = .out (calleeOut r o) ∧ Fits page s' is' below around := by
  induction xs with
  | nil =>
    intro s is o mode _ stays fits
    exact .inr ⟨s, is, ⟨[], rfl, rfl⟩, by rw [stays rfl]; exact mode, fits⟩
  | cons x xs ih =>
    intro s is o mode all _ fits
    cases is with
    | nil => exact .inl fits.over
    | cons i rest =>
      have r_ : r = some x := all x (List.mem_cons_self ..)
      subst r_
      have stack : s.stack = .closedCallee x :: fill page.owed (calleeStack xs below) := fits.stack
      have moved : step i s = { s.hear i.cancel with
          stack := fill page.owed (calleeStack xs below),
          mode := .out (calleeOut (some x) o) } := by
        rw [step_pass mode stack i]
        cases o <;> rfl
      obtain ⟨_, _, fresh, noticed, errors⟩ := hear_keeps s i.cancel
      have fits' : Fits page (step i s) rest (calleeStack xs below) around := by
        refine fits.silent ?_ ?_ ?_ ?_ ?_ ?_ fits.around <;> rw [moved] <;>
          first | rfl | assumption
      have twice : calleeOut (some x) (calleeOut (some x) o) = calleeOut (some x) o := by
        cases o <;> rfl
      rcases ih (o := calleeOut (some x) o) (by rw [moved])
        (fun y m => all y (List.mem_cons_of_mem _ m)) (fun _ => twice) fits' with
        over | ⟨s', is', ⟨used, rfl, state⟩, mode', last⟩
      · exact .inl over
      · exact .inr ⟨s', is', ⟨i :: used, rfl, state⟩, mode'.trans (by rw [twice]), last⟩

/-- What gets out of a generator may leave its caller. -/
theorem allows_calleeOut {b r : Option Exit} {around : List Around} {k below : Stack}
    {xs : List Exit} {out : Out} (called : CalleeGrows b r k xs below)
    (near : norm (surrounds (b <|> r) around) = norm (view none below))
    (allows : ∀ x, out = .leave x → Allows (surrounds r (surrounds b around)) x) :
    ∀ x, calleeOut r out = .leave x → Allows (surrounds (b <|> r) around) x := by
  intro x e
  cases r with
  | none =>
    have := allows x e
    cases b <;> exact this
  | some y =>
    have same : x = y := by
      cases out with
      | value v => cases e; rfl
      | thrown no err => cases e
      | leave z => cases e; exact allows x rfl
    subst same
    exact allows_near near.symm (called.some_ x rfl).2.2.1

theorem callFits : CallFits := by
  intro p most ih around page s is k short mode fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around _ page fits.over)⟩
  | cons i rest =>
    have moved := step_run mode i
    have loud : Loud (s.hear i.cancel) (step i s) :=
      moved ▸ ⟨_, [], rfl, fun _ h => by cases h⟩
    have syncs := fits.begins loud
    obtain ⟨page1, entered, rep, _, mode1, fits1⟩ := syncs.enters
      (kind := .generator) (frame := .callee) (p := p)
      (inner := surrounds (hears page).replaced around)
      none fits.reached moved rfl syncs.around
    obtain ⟨n, h⟩ := ih p _ _ _ rest _ (by simpa using short) mode1 fits1
    refine ⟨n + 1, ?_⟩
    unfold Reaches
    rw [reads_loud (body := fun now => enter .generator >>= fun id =>
      callee (reads n now p) >>= fun out =>
        event (.left id .generator .finished) >>= fun _ => pure out) (by rw [reads]; rfl)
      syncs loud (pre_after _ _), bind_ok entered]
    have calm (out : Out) : Heeds (event (.left (s.hear i.cancel).fresh .generator .finished) >>=
        fun _ => (pure out : Read Out)) := (heeds_event _).bind fun _ => heeds_pure _
    rcases h with h | ⟨out, page2, s2, is2, k2, read, lands⟩
    · exact .inl (stops_bind (callee_stops h) calm)
    rw [bind_ok (callee_ok read)]
    obtain ⟨xs, below, rfl, called⟩ := grows_callee page1.replaced lands.grows rfl
    cases is2 with
    | nil => exact .inl (calm _ _ (by rw [hears_replaced]; exact lands.fits.over))
    | cons j later =>
      have near0 : norm (surrounds page1.replaced around) = norm (view none k) := by
        rw [rep]
        exact syncs.around
      have near := grows_around called.grows near0
      have moved2 : step j s2 = { s2.hear j.cancel with
          stack := fill page2.owed (calleeStack xs below), mode := .out out }.emit
            [.left (s.hear i.cancel).fresh .generator .finished] := by
        rw [step_pass lands.mode lands.fits.stack j]
        cases out <;> rfl
      obtain ⟨q, heard, rep2, _, fits2⟩ := lands.fits.leaves (around := around)
        (page1.replaced <|> page2.replaced) moved2 (fun _ h => by cases h)
        (by rw [view_calleeStack]; exact near)
      rw [bind_ok heard]
      have all : ∀ y ∈ xs, page2.replaced = some y := by
        intro y m
        cases r : page2.replaced with
        | none => rw [called.none_ r] at m; cases m
        | some x => rw [(called.some_ x r).2.1 y m]
      have stays : xs = [] → calleeOut page2.replaced out = out := by
        intro e
        cases r : page2.replaced with
        | none => rfl
        | some x => exact absurd e (called.some_ x r).1
      rcases callee_steps page2.replaced xs (by rw [moved2]; rfl) all stays fits2 with
        over | ⟨s3, is3, ⟨more, rfl, state3⟩, mode3, fits3⟩
      · exact .inl over
      · obtain ⟨used, rfl, state⟩ := lands.used
        refine .inr ⟨_, q, s3, is3, below, rfl, ⟨i :: used ++ j :: more, by simp, ?_⟩, mode3,
          fits3, ?_, ?_⟩
        · rw [state3, state]
          exact (after_append (step i s) used (j :: more)).symm
        · rw [rep2]
          have same : page.replaced = page1.replaced := by rw [rep, hears_other page]
          rw [same]
          exact called.grows
        · rw [rep2]
          refine allows_calleeOut called near ?_
          rw [rep]
          exact lands.allows

end Cringle.Tracked.Meaning

