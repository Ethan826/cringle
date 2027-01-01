import CzeroSteps
/-! A piece under a block of the library, and what the block does after it. `Arrives` is `Reaches`
for a reader that starts later than the construct does. -/
namespace Cringle.Tracked.Meaning

/-- The reader goes on at `q`, and ends as the piece that started at `page` and `s` has to. -/
def Arrives (m : Read Out) (q page : Page) (s : State) (is : List Input) (k : Stack)
    (around : List Around) : Prop :=
  Stops (m q) ∨ ∃ out page' s' is' k',
    m q = .ok (out, page') ∧ Lands page s is k around out page' s' is' k'

theorem Arrives.of_eq {m m' : Read Out} {q q' page : Page} {s : State} {is : List Input}
    {k : Stack} {around : List Around} (same : m q = m' q')
    (h : Arrives m' q' page s is k around) : Arrives m q page s is k around := by
  unfold Arrives
  rw [same]
  exact h

theorem Arrives.onward {m : Read Out} {q page page0 : Page} {s s0 : State} {is is0 : List Input}
    {k k0 : Stack} {around : List Around} (h : Arrives m q page s is k around)
    (onward : Onward page0 s0 is0 k0 page s is k) : Arrives m q page0 s0 is0 k0 around := by
  rcases h with stops | ⟨o, q', t, js, k', read, lands⟩
  · exact .inl stops
  · exact .inr ⟨o, q', t, js, k', read, onward.lands lands⟩

/-! ## The end of the trace -/

theorem calm_reads (n : Nat) (around : List Around) (p : Prog) :
    Calm (reads (n + 1) around p) := by
  intro page h
  rw [reads, bind_ok (hear_eq page),
    bind_ok (show (get : Read Page) (hears page) = .ok (hears page, hears page) from rfl)]
  simp only [hears_nil h, h, List.isEmpty_nil, ite_true]
  trivial

theorem calm_part {inside : Read Out} (h : Calm inside) : Calm (part inside) := by
  intro page e
  have ended := h { page with replaced := none } e
  cases r : inside { page with replaced := none } with
  | error x => rw [part_error r]; rw [r] at ended; exact ended
  | ok x =>
    obtain ⟨out, q⟩ := x
    rw [r] at ended
    rw [part_ok r]
    have calm : Calm (closes q.replaced out) := by
      unfold closes
      split
      · exact calm_hear.bind fun _ => (calm_note _ _).bind fun _ => calm_pure _
      · exact calm_pure _
      · exact calm_pure _
    exact calm _ ended

theorem calm_throws (e : Err) (by_ : By) : Calm (throws e by_) :=
  (calm_raised e by_).bind fun _ => calm_pure _

theorem calm_refuse (x : Exit) (e : Err) : Calm (refuse x e) :=
  (calm_raised e _).bind fun _ => (calm_note _ _).bind fun _ => calm_pure _

theorem calm_look (around : List Around) (out : Out) : Calm (look around out) := by
  unfold look
  refine calm_get.bind fun page => (calm_here around).bind fun now => ?_
  split
  · exact (calm_atOnce _).bind fun _ => calm_pure _
  · exact (calm_atOnce _).bind fun _ => calm_pure _
  · exact calm_pure _

theorem calm_endBlock (around : List Around) (out : Out) : Calm (endBlock around out) := by
  unfold endBlock
  refine (calm_here around).bind fun now => ?_
  split
  · exact calm_refuse _ _
  · exact (calm_note _ _).bind fun _ => calm_refuse _ _
  · exact calm_look _ _

theorem calm_event (e : Event) : Calm (event e) := calm_hear.bind fun _ => calm_atOnce e

theorem calm_enter (kind : Kind) : Calm (enter kind) :=
  calm_number.bind fun _ => (calm_atOnce _).bind fun _ => calm_pure _

/-! ## The part of a block, and what follows it -/

theorem part_same {a b : Read Out} {page : Page}
    (h : a { page with replaced := none } = b { page with replaced := none }) :
    part a page = part b page := by
  cases r : b { page with replaced := none } with
  | error e => rw [part_error (h.trans r), part_error r]
  | ok x => rw [part_ok (h.trans r), part_ok r]

/-- As `Pieces.part`, and the result is the same with more fuel. -/
theorem Pieces.steady {most : Nat} (ih : Pieces most) {p : Prog} {page : Page} {s : State}
    {is : List Input} {k : Stack} {inner : List Around} (short : is.length ≤ most)
    (mode : s.mode = .run p) (shuts : Shuts k)
    (fits : Fits { page with replaced := none } s is k inner) :
    ∃ n, (∀ m, n ≤ m → Meaning.part (reads m inner p) page = Meaning.part (reads n inner p) page) ∧
      (Stops (Meaning.part (reads n inner p) page) ∨
        ∃ out page' s' is', Meaning.part (reads n inner p) page = .ok (out, page') ∧
          PartEnds page s is k inner out page' s' is') := by
  obtain ⟨n, h⟩ := ih p inner _ s is k short mode fits
  refine ⟨n, fun m le => part_same (reads_reaches le h), ?_⟩
  rcases partFits _ inner page s is k shuts fits.around h with stops | ⟨o, q, t, js, r, rep, l⟩
  · exact .inl stops
  · exact .inr ⟨o, q, t, js, r, l.used, l.mode, rep, l.fits, l.allows⟩

/-- A part, and then `tail`. Only the case that the machine goes on after the part is left. -/
theorem Pieces.under {most : Nat} (ih : Pieces most) {p : Prog} {page : Page} {s : State}
    {is : List Input} {k : Stack} {inner : List Around} (short : is.length ≤ most)
    (mode : s.mode = .run p) (shuts : Shuts k)
    (fits : Fits { page with replaced := none } s is k inner)
    {page0 : Page} {s0 : State} {is0 : List Input} {k0 : Stack} {around : List Around}
    (tail : Nat → Out → Read Out) (heeds : ∀ m out, Heeds (tail (m + 1) out))
    (goes : ∀ out page2 s2 j later, later.length ≤ most →
      PartEnds page s is k inner out page2 s2 (j :: later) →
      ∃ n, ∀ m, n ≤ m → Arrives (tail m out) page2 page0 s0 is0 k0 around) :
    ∃ n, ∀ m, n ≤ m →
      Arrives (Meaning.part (reads m inner p) >>= tail m) page page0 s0 is0 k0 around := by
  obtain ⟨n, same, h⟩ := ih.steady short mode shuts fits
  rcases h with stops | ⟨out, page2, s2, is2, read, ends⟩
  · refine ⟨n + 1, fun m le => .inl ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact stops_bind (by rw [same _ (by omega)]; exact stops) (heeds m)
  · cases is2 with
    | nil =>
      refine ⟨n + 1, fun m le => .inl ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [bind_ok ((same _ (by omega)).trans read)]
      refine heeds m out page2 ?_
      have over := ends.fits.over
      rw [hears_replaced] at over
      exact over
    | cons j later =>
      have fewer : later.length ≤ most := by
        obtain ⟨used, e, _⟩ := ends.used
        have := congrArg List.length e
        simp at this
        omega
      obtain ⟨n', go⟩ := goes out page2 s2 j later fewer ends
      exact ⟨n + n', fun m le =>
        .of_eq (bind_ok ((same m (by omega)).trans read)) (go m (by omega))⟩

/-- A block of the library: the reader enters it, goes through its part, and then does `tail`. -/
theorem Pieces.block {most : Nat} (ih : Pieces most) {page : Page} {s : State} {i : Input}
    {rest : List Input} {k : Stack} {around : List Around} {kind : Kind} {frame : Id → Frame}
    {p : Prog} {t : State} (inner : Id → List Around) (tail : Nat → Id → Out → Read Out)
    (heeds : ∀ m id out, Heeds (tail (m + 1) id out)) (short : rest.length ≤ most)
    (reached : ∃ p world, s = run p world)
    (syncs : Syncs (after (step i s) rest).trace page t k around)
    (moved : step i s = t.enter kind frame p)
    (fills : fill page.owed (frame t.fresh :: k) = frame t.fresh :: fill page.owed k)
    (shuts : Shuts (frame t.fresh :: k))
    (near : norm (inner t.fresh) = norm (view none (frame t.fresh :: k)))
    {page0 : Page} {s0 : State} {is0 : List Input} {k0 : Stack}
    (goes : ∀ out page1 page2 s2 j later, later.length ≤ most → page1.replaced = page.replaced →
      PartEnds page1 (step i s) rest (frame t.fresh :: k) (inner t.fresh) out page2 s2
        (j :: later) →
      ∃ n, ∀ m, n ≤ m → Arrives (tail m t.fresh out) page2 page0 s0 is0 k0 around) :
    ∃ n, ∀ m, n ≤ m → Arrives (enter kind >>= fun id => Meaning.part (reads m (inner id) p) >>=
      tail m id) page page0 s0 is0 k0 around := by
  obtain ⟨page1, entered, rep, _, mode1, fits1⟩ := syncs.enters (kind := kind) (frame := frame)
    (p := p) (inner := inner t.fresh) none reached moved fills near
  obtain ⟨n, go⟩ := ih.under short mode1 shuts fits1 (fun m => tail m t.fresh)
    (fun m => heeds m _) fun out page2 s2 j later fewer ends =>
      goes out page1 page2 s2 j later fewer rep ends
  exact ⟨n, fun m le => .of_eq (bind_ok entered) (go m le)⟩

/-- From the start of a construct to the end of its part. -/
theorem PartEnds.before {page0 page page' q : Page} {s s' : State} {rest later : List Input}
    {i : Input} {f : Frame} {k : Stack} {inner : List Around} {out : Out}
    (h : PartEnds page (step i s) rest (f :: k) inner out page' s' later)
    (same : q.replaced = page0.replaced) : Onward page0 s (i :: rest) k q s' later k := by
  obtain ⟨used, rfl, state⟩ := h.used
  exact ⟨⟨i :: used, rfl, state⟩, by rw [same]; exact .same⟩

theorem hears_keeps_replaced (page : Page) : (hears page).replaced = page.replaced := by
  rw [hears_other]

theorem event_then {α : Type} (e : Event) (f : Unit → Read α) (page : Page) :
    (event e >>= f) page = (atOnce e >>= f) (hears page) := by
  unfold event
  rw [bind_assoc, bind_ok (hear_eq page)]

/-- The block only says that it is left, and the outcome goes on. -/
theorem PartEnds.leaves {page0 page1 page2 : Page} {s s2 : State} {i j : Input}
    {rest later : List Input} {f : Frame} {k : Stack} {inner around : List Around} {out : Out}
    {e : Event} (ends : PartEnds page1 (step i s) rest (f :: k) inner out page2 s2 (j :: later))
    (fixed : ∀ owed, fill owed (f :: k) = f :: fill owed k)
    (first : page1.replaced = page0.replaced)
    (near : norm (surrounds page0.replaced around) = norm (view none k))
    (passes : ∀ t : State, t.pass out f = ({ t with mode := .out out } : State).emit [e])
    (noise : ∀ r, e ≠ .cancel r)
    (allows : ∀ x, out = .leave x → Allows (surrounds page0.replaced around) x) :
    Arrives (event e >>= fun _ => pure out) page2 page0 s (i :: rest) k around := by
  have moved := step_pass ends.mode (ends.fits.stack.trans (fixed _)) j
  rw [passes] at moved
  have loud : Loud (s2.hear j.cancel) (step j s2) := by
    rw [moved]; exact ⟨_, [], rfl, noise⟩
  have syncs := ends.syncs (around := around) (by rw [first]; exact near) loud
  have rep : (hears page2).replaced = page0.replaced :=
    (hears_keeps_replaced page2).trans (ends.replaced.trans first)
  obtain ⟨q, r, s3, rep3, _⟩ := (syncs.mode (.out out)).emit (e := e) (by
    have pre := pre_after (step j s2) later
    rw [moved] at pre ⊢
    exact pre)
  refine .of_eq (event_then e _ page2) (.inr (Turn.reaches ?_ (ends.onward (q := hears page2)
    first (hears_keeps_replaced page2)) ends.fits.reached))
  refine ⟨out, q, by rw [bind_ok r]; rfl, by rw [moved]; rfl, ?_, rep3, fun x e' => ?_⟩
  · rw [moved] at s3 ⊢
    exact s3
  · rw [rep3, rep]
    exact allows x e'

/-- A construct whose first step records an event. `body` is the reader after its `here`. -/
theorem next_block {p : Prog} (body : Nat → List Around → List Around → Read Out)
    (reading : ∀ n around, reads (n + 1) around p = opening (here around >>= body n around))
    (loud : ∀ (t : State) b, Loud t (t.begin b p))
    (blocks : ∀ most, Pieces most → ∀ page page0 s i rest k around, rest.length ≤ most →
      (∃ p world, s = run p world) → page.replaced = page0.replaced →
      step i s = (s.hear i.cancel).begin i.breaks p →
      Syncs (after (step i s) rest).trace page (s.hear i.cancel) k around →
      ∃ n, ∀ m, n ≤ m → Arrives (body m around (surrounds page.replaced around)) page page0 s
        (i :: rest) k around) : Next p := by
  intro most ih around page s is k short mode fits
  cases is with
  | nil => exact ⟨1, .inl (heeds_reads 0 around p page fits.over)⟩
  | cons i rest =>
    have moved := step_run mode i
    have loud' : Loud (s.hear i.cancel) (step i s) := moved ▸ loud _ _
    have syncs := fits.begins loud'
    obtain ⟨n, go⟩ := blocks most ih (hears page) page s i rest k around (by simpa using short)
      fits.reached (hears_keeps_replaced page) moved syncs
    refine ⟨n + 1, ?_⟩
    exact Arrives.of_eq (reads_loud (reading n around) syncs loud' (pre_after _ _))
      (go n (Nat.le_refl n))

/-- An error that the block throws at its end, and then the block is over. -/
theorem Turn.throwsEnd {whole : Trace} {page : Page} {t : State} {k : Stack}
    {around : List Around} (h : Syncs whole page t k around) {e : Err} {by_ : By}
    (pre : ((t.throw e by_).endBlock (.thrown t.fresh e)).trace <+: whole) :
    Turn whole page k around (Meaning.throws e by_ >>= Meaning.endBlock around)
      ((t.throw e by_).endBlock (.thrown t.fresh e)) := by
  obtain ⟨q, r, s, rep, _⟩ := h.throws ((pre_endBlock _ _).trans pre)
  obtain ⟨o, q', r', mode, s', rep', allows⟩ :=
    Turn.endBlock s (o := .thrown t.fresh e) (fun _ h => by cases h) pre
  exact ⟨o, q', by rw [bind_ok r]; exact r', mode, s', rep'.trans rep, allows⟩

end Cringle.Tracked.Meaning
