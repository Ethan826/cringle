import CzeroLeaves
/-! `tryFinally` fits. The cleanup runs under the exit that the body left by, and JavaScript drops
that exit if the cleanup throws or jumps. -/
namespace Cringle.Tracked.Meaning

/-- What surrounds the code of a plain `finally`. -/
def finallyInside (out : Out) (around : List Around) : List Around :=
  match out with
  | .leave x => .closing x :: around
  | _ => around

/-- What the reader does after the code of a plain `finally`. -/
def finallyEnds (id : Id) (tail : Tail) (out result : Out) : Read Out := do
  if let .leave x := out then
    if (result matches .thrown ..) || (result matches .value _) && tail = .jumps then
      modify fun page => { page with replaced := page.replaced <|> some x }
  match result, tail with
  | .value _, .falls => event (.left id .plain .finished); return out
  | .value _, .jumps => event (.left id .plain .jumped); return result
  | _, _ => event (.left id .plain .cut); return result

/-- The exit that JavaScript drops here. -/
def finallyDrops (out result : Out) (tail : Tail) : Option Exit :=
  match out, result, tail with
  | .leave x, .thrown .., _ | .leave x, .value _, .jumps => some x
  | _, _, _ => none

def finallyHow (result : Out) (tail : Tail) : Ending :=
  match result, tail with
  | .value _, .falls => .finished
  | .value _, .jumps => .jumped
  | _, _ => .cut

def finallyOut (out result : Out) (tail : Tail) : Out :=
  match result, tail with
  | .value _, .falls => out
  | _, _ => result

def finallyReplaced (r dropped : Option Exit) : Option Exit :=
  match dropped with
  | some x => r <|> some x
  | none => r

def finallyRemembered (k : Stack) (dropped : Option Exit) : Stack :=
  match dropped with
  | some x => remember x k
  | none => k

theorem finallyEnds_eq (id : Id) (tail : Tail) (out result : Out) (page : Page) :
    finallyEnds id tail out result page =
      (event (.left id .plain (finallyHow result tail)) >>= fun _ =>
        (pure (finallyOut out result tail) : Read Out))
        { page with replaced := finallyReplaced page.replaced (finallyDrops out result tail) } := by
  cases out <;> cases result <;> cases tail <;> rfl

theorem endFinally_eq (s : State) (id : Id) (tail : Tail) (out result : Out) :
    s.endFinally id out tail result = { s with
      stack := finallyRemembered s.stack (finallyDrops out result tail),
      mode := .out (finallyOut out result tail) }.emit
        [.left id .plain (finallyHow result tail)] := by
  cases out <;> cases result <;> cases tail <;> rfl

theorem fill_finallyRemembered (owed : List (Id × Id × Prog)) (k : Stack) (d : Option Exit) :
    fill owed (finallyRemembered k d) = finallyRemembered (fill owed k) d := by
  cases d
  · rfl
  · exact fill_remember _ _ _

theorem heeds_finallyEnds (id : Id) (tail : Tail) (out result : Out) :
    Heeds (finallyEnds id tail out result) := by
  intro page h
  rw [finallyEnds_eq]
  exact ((heeds_event _).bind fun _ => heeds_pure _) _ (by rw [hears_replaced]; exact h)

theorem finallyDrops_leave {out result : Out} {tail : Tail} {x : Exit}
    (h : finallyDrops out result tail = some x) : out = .leave x := by
  cases out <;> cases result <;> cases tail <;> cases h <;> rfl

/-- The frame of a running `finally` stays on top, whatever the exit is. -/
theorem grows_finally {id : Id} {out : Out} {tail : Tail} {r r' : Option Exit} {k k' : Stack}
    (allows : ∀ x, out = .leave x → Allows (view none k) x)
    (h : Grows r (.inFinally id out tail :: k) r' k') :
    ∃ below, k' = .inFinally id out tail :: below ∧ Grows r k r' below ∧
      ∀ x, out = .leave x → Allows (view none below) x := by
  cases out with
  | leave y =>
    obtain ⟨below, e, grown, allowed⟩ := grows_inFinally (allows y rfl) h
    exact ⟨below, e, grown, fun _ e => by cases e; exact allowed⟩
  | value v =>
    obtain ⟨below, e, grown⟩ := grows_passed rfl (fun _ _ _ h => by cases h) h
    exact ⟨below, e, grown, fun _ e => by cases e⟩
  | thrown no err =>
    obtain ⟨below, e, grown⟩ := grows_passed rfl (fun _ _ _ h => by cases h) h
    exact ⟨below, e, grown, fun _ e => by cases e⟩

/-- An exit that leaves the code of a `finally` may leave the block. -/
theorem allows_finallyOut {r : Option Exit} {around : List Around} {out result : Out} {tail : Tail}
    (first : ∀ x, out = .leave x → Allows (surrounds r around) x)
    (second : ∀ x, result = .leave x → Allows (surrounds r (finallyInside out around)) x) :
    ∀ x, finallyOut out result tail = .leave x →
      Allows (surrounds (finallyReplaced r (finallyDrops out result tail)) around) x := by
  intro x e
  cases result with
  | thrown no err => cases tail <;> cases e
  | value v =>
    cases tail with
    | jumps => cases e
    | falls => cases out <;> first | cases e; done | exact first x e
  | leave y =>
    cases e
    have second := second x rfl
    cases out with
    | value v => exact second
    | thrown no err => exact second
    | leave z =>
      cases r with
      | some w => exact second
      | none =>
        cases (show x = z from second)
        exact first x rfl

/-- The code of a `finally`, from its start to the end of the block. -/
theorem finally_reaches {most : Nat} (ih : Pieces most) {cleanup : Prog} {id : Id} {tail : Tail}
    {out : Out} {around : List Around} {page : Page} {s : State} {is : List Input} {k : Stack}
    (short : is.length ≤ most) (mode : s.mode = .run cleanup)
    (fits : Fits page s is (.inFinally id out tail :: k) (finallyInside out around))
    (near : norm (surrounds page.replaced around) = norm (view none k))
    (allows : ∀ x, out = .leave x → Allows (surrounds page.replaced around) x) :
    ∃ n, ∀ m, n ≤ m →
      Reaches (reads m (finallyInside out around) cleanup >>= finallyEnds id tail out)
        page s is k around := by
  obtain ⟨n, h⟩ := ih cleanup _ page s is _ short mode fits
  refine ⟨n, fun m le => ?_⟩
  have same := reads_reaches le h
  unfold Reaches
  rcases h with h | ⟨result, page', s', is', k', read, lands⟩
  · exact .inl (stops_bind (by rw [same]; exact h) fun _ => heeds_finallyEnds _ _ _ _)
  rw [bind_ok (same.trans read)]
  obtain ⟨below, rfl, grown, allowed⟩ :=
    grows_finally (fun x e => allows_near near (allows x e)) lands.grows
  cases is' with
  | nil => exact .inl (heeds_finallyEnds _ _ _ _ _ lands.fits.over)
  | cons i rest =>
    right
    have near' := grows_around grown near
    have last : Grows page'.replaced below
        (finallyReplaced page'.replaced (finallyDrops out result tail))
        (finallyRemembered below (finallyDrops out result tail)) := by
      cases d : finallyDrops out result tail with
      | none => exact .same
      | some x => exact .more .same (allowed x (finallyDrops_leave d))
    have stack : s'.stack = .inFinally id out tail :: fill page'.owed below := lands.fits.stack
    have moved := (step_pass lands.mode stack i).trans (endFinally_eq _ id tail out result)
    dsimp only at moved
    rw [← fill_finallyRemembered] at moved
    obtain ⟨q, read', rep, _, fits'⟩ := lands.fits.leaves (around := around) _ moved
      (fun _ h => by cases h) (grows_around last near')
    obtain ⟨used, rfl, state⟩ := lands.used
    refine ⟨finallyOut out result tail, q, step i s', rest, _, ?_, ⟨used ++ [i], by simp, ?_⟩,
      by rw [moved]; rfl, fits', rep ▸ grows_trans_ grown last, ?_⟩
    · rw [finallyEnds_eq, bind_ok read']
      rfl
    · rw [state, after_append]
      rfl
    · rw [rep]
      exact allows_finallyOut (fun x e => allows_near near'.symm (allowed x e)) lands.allows

theorem finally_why (out : Out) : State.why out = Meaning.why out := by cases out <;> rfl

theorem near_finally {r : Option Exit} {around : List Around} {k : Stack} {id : Id} {tail : Tail}
    {out : Out} (near : norm (surrounds r around) = norm (view none k))
    (allows : ∀ x, out = .leave x → Allows (surrounds r around) x) :
    norm (surrounds r (finallyInside out around)) =
      norm (view none (.inFinally id out tail :: k)) := by
  cases out with
  | value v => exact near
  | thrown no e => exact near
  | leave x =>
    have outer := norm_cons near (.closing x)
    cases r with
    | none => exact outer
    | some y =>
      cases (show x = y from allows x rfl)
      exact outer

theorem tryFinallyFits : TryFinallyFits := by
  intro p cleanup tail most ih around page s is k short mode fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around _ page fits.over)⟩
  | cons i rest =>
    have moved := step_run mode i
    have loud : Loud (s.hear i.cancel) (step i s) :=
      moved ▸ ⟨_, [], rfl, fun _ h => by cases h⟩
    have syncs := fits.begins loud
    obtain ⟨page1, entered, rep, _, mode1, fits1⟩ := syncs.enters
      (kind := .plain) (frame := (.tryFinally · cleanup tail)) (p := p) (inner := around)
      (hears page).replaced fits.reached moved rfl syncs.around
    rw [← rep] at fits1
    have fits1 : Fits page1 (step i s) rest
      (.tryFinally (s.hear i.cancel).fresh cleanup tail :: k) around := fits1
    have begin_ : Onward page s (i :: rest) k page1 (step i s) rest k :=
      ⟨⟨[i], rfl, rfl⟩, by rw [rep, hears_other page]; exact .same⟩
    obtain ⟨n, h⟩ := ih p around page1 _ rest _ (by simpa using short) mode1 fits1
    have reading (m : Nat) : reads (m + 1) around (.tryFinally p cleanup tail) page =
        (reads m around p >>= fun out =>
          event (.clean (s.hear i.cancel).fresh .plain (Meaning.why out)) >>= fun _ =>
          reads m (finallyInside out around) cleanup >>=
            finallyEnds (s.hear i.cancel).fresh tail out) page1 := by
      rw [reads_loud (body := fun _ => enter .plain >>= fun id => reads m around p >>= fun out =>
        event (.clean id .plain (Meaning.why out)) >>= fun _ =>
        reads m (finallyInside out around) cleanup >>= finallyEnds id tail out) (by rw [reads]; rfl)
        syncs loud (pre_after _ _), bind_ok entered]
    have heeds (m : Nat) (out : Out) :
        Heeds (event (.clean (s.hear i.cancel).fresh .plain (Meaning.why out)) >>= fun _ =>
          reads (m + 1) (finallyInside out around) cleanup >>=
            finallyEnds (s.hear i.cancel).fresh tail out) :=
      (heeds_event _).bind fun _ => (heeds_reads _ _ _).bind fun _ => heeds_finallyEnds _ _ _ _
    have same (m : Nat) (le : n ≤ m) := reads_reaches le h
    rcases h with h | ⟨out, page2, s2, is2, k2, read, lands⟩
    · refine ⟨n + 2, .inl ?_⟩
      rw [reading]
      exact stops_bind (by rw [same _ (Nat.le_succ n)]; exact h) (heeds n)
    have read' (m : Nat) (le : n ≤ m) := (same m le).trans read
    obtain ⟨below, rfl, grown⟩ := grows_passed rfl (fun _ _ _ h => by cases h) lands.grows
    cases is2 with
    | nil =>
      refine ⟨n + 2, .inl ?_⟩
      rw [reading, bind_ok (read' _ (Nat.le_succ n))]
      exact heeds n out page2 lands.fits.over
    | cons j later =>
      -- The body is over, and its cleanup starts.
      have near2 : norm (surrounds page2.replaced around) = norm (view none below) :=
        lands.fits.around
      have moved2 : step j s2 = { s2.hear j.cancel with
          stack := fill page2.owed (.inFinally (s.hear i.cancel).fresh out tail :: below),
          mode := .run cleanup }.emit
            [.clean (s.hear i.cancel).fresh .plain (Meaning.why out)] := by
        rw [step_pass lands.mode lands.fits.stack j, ← finally_why]
        rfl
      obtain ⟨q, heard, rep2, _, fits2⟩ := lands.fits.leaves
        (around := finallyInside out around) page2.replaced moved2 (fun _ h => by cases h)
        (near_finally near2 lands.allows)
      obtain ⟨used, split_, state⟩ := lands.used
      have short2 : later.length ≤ most := by
        have := congrArg List.length split_
        simp only [List.length_append, List.length_cons] at this short
        omega
      obtain ⟨m, h'⟩ := finally_reaches ih short2 (by rw [moved2]; rfl) fits2
        (rep2 ▸ near2) (rep2 ▸ lands.allows)
      have onward : Onward page1 (step i s) rest k q (step j s2) later below :=
        ⟨⟨used ++ [j], by rw [split_]; simp, by rw [state, after_append]; rfl⟩, rep2 ▸ grown⟩
      refine ⟨max n m + 1, ?_⟩
      unfold Reaches
      rw [reading, bind_ok (read' _ (Nat.le_max_left n m)), bind_ok heard]
      rcases h' _ (Nat.le_max_right n m) with h' | ⟨o, p, t, js, k3, r, l⟩
      · exact .inl h'
      · exact .inr ⟨o, p, t, js, k3, r, begin_.lands (onward.lands l)⟩

end Cringle.Tracked.Meaning

