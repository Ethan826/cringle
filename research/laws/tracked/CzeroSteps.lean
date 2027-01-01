import CzeroEvents
/-! The start and the end of a step that records events, and a piece under a block of the library.
CzeroLines.lean and CzeroHandle.lean show how a construct uses these. -/
namespace Cringle.Tracked.Meaning

/-- After `hear`, the page is where the machine is when its rule starts. `k'` and `around'` describe
the stack that the rule gets: for `pass`, the top frame is gone. -/
theorem Fits.syncs {page : Page} {s t : State} {i : Input} {is : List Input} {k k' : Stack}
    {around around' : List Around} (h : Fits page s (i :: is) k around)
    (loud : Loud t (step i s))
    (trace : t.trace = (s.hear i.cancel).trace) (aborted : t.aborted = (s.hear i.cancel).aborted)
    (fresh : t.fresh = s.fresh) (noticed : t.noticed = s.noticed) (errors : t.errors = s.errors)
    (stack : t.stack = fill page.owed k')
    (near : norm (surrounds page.replaced around') = norm (view none k')) :
    Syncs (after (step i s) is).trace (Meaning.hears page) t k' around' := by
  obtain ⟨e, es, told, noise⟩ := loud
  rw [trace] at told
  rw [hears_event h.same told noise]
  refine ⟨?_, fresh.symm, aborted.symm, noticed.symm, errors ▸ h.errors, stack, fresh ▸ h.owed,
    near⟩
  rw [after_trace, told, trace, List.append_assoc]

/-- The same for the first step of a piece. -/
theorem Fits.begins {page : Page} {s : State} {i : Input} {is : List Input} {k : Stack}
    {around : List Around} (h : Fits page s (i :: is) k around)
    (loud : Loud (s.hear i.cancel) (step i s)) :
    Syncs (after (step i s) is).trace (Meaning.hears page) (s.hear i.cancel) k around := by
  obtain ⟨_, stack, fresh, noticed, errors⟩ := hear_keeps s i.cancel
  exact h.syncs loud rfl rfl fresh noticed errors (stack.trans h.stack) h.around

/-- At the end of a step, the page fits again. -/
theorem Syncs.fits {page : Page} {s : State} {i : Input} {is : List Input} {k : Stack}
    {around : List Around} (h : Syncs (after (step i s) is).trace page (step i s) k around)
    (reached : ∃ p world, s = run p world) : Fits page (step i s) is k around := by
  refine ⟨?_, h.errors, h.stack, h.owed, h.around, reached_after reached [i]⟩
  have left : page.left = ahead (step i s) is :=
    List.append_cancel_left (h.left.symm.trans (after_trace is _))
  unfold pageOf
  rw [← left, ← h.fresh, ← h.canceled, ← h.noticed]

/-- A piece whose last step ends with this outcome. -/
theorem Turn.reaches {page page' : Page} {s s' : State} {i : Input} {is rest : List Input}
    {k k' : Stack} {around : List Around} {m : Read Out}
    (turn : Turn (after (step i s') rest).trace page' k' around m (step i s'))
    (onward : Onward page s is k page' (step i s') rest k')
    (reached : ∃ p world, s' = run p world) :
    ∃ out q t js j, m page' = .ok (out, q) ∧ Lands page s is k around out q t js j := by
  obtain ⟨out, q, read, mode, syncs, rep, allows⟩ := turn
  exact ⟨out, q, _, rest, k', read, onward.lands
    ⟨⟨[], rfl, rfl⟩, mode, syncs.fits reached, rep ▸ .same, allows⟩⟩

/-- How `reads` begins, for every construct. -/
def opening (m : Read Out) : Read Out := hear >>= fun _ => get >>= fun page : Page =>
  if page.left.isEmpty then (throw .cut : Read PUnit) >>= fun _ => m else m

/-- Where the first step records an event, `reads` goes straight to its construct. -/
theorem reads_loud {n : Nat} {around : List Around} {p : Prog} {page : Page}
    {body : List Around → Read Out} {whole : Trace} {t t' : State} {k : Stack}
    (reading : reads (n + 1) around p = opening (here around >>= body))
    (syncs : Syncs whole (hears page) t k around) (loud : Loud t t')
    (pre : t'.trace <+: whole) :
    reads (n + 1) around p page = body (surrounds (hears page).replaced around) (hears page) := by
  obtain ⟨e, es, told, _⟩ := loud
  obtain ⟨more, left, _⟩ := syncs.rest told pre
  rw [reading]
  unfold opening
  rw [bind_ok (hear_eq page),
    bind_ok (show (get : Read Page) (hears page) = .ok (hears page, hears page) from rfl), left]
  exact bind_ok (here_eq _ _)

/-- A construct that is over after one step, which records an event. -/
theorem next_turn {p : Prog} (body : List Around → List Around → Read Out)
    (reading : ∀ around, reads 1 around p = opening (here around >>= body around))
    (loud : ∀ (t : State) b, Loud t (t.begin b p))
    (turns : ∀ whole page (t : State) k around b, Syncs whole page t k around →
      (t.begin b p).trace <+: whole →
      Turn whole page k around (body around (surrounds page.replaced around)) (t.begin b p)) :
    Next p := by
  intro most _ around page s is k _ mode fits
  refine ⟨1, ?_⟩
  cases is with
  | nil => exact .inl (heeds_reads 0 around p page fits.over)
  | cons i rest =>
    have moved := step_run mode i
    have loud' : Loud (s.hear i.cancel) (step i s) := moved ▸ loud _ _
    have syncs := fits.begins loud'
    have pre := pre_after (step i s) rest
    have turn := turns _ _ _ _ _ i.breaks syncs (moved ▸ pre)
    rw [← moved] at turn
    obtain ⟨o, q, t, js, j, read, lands⟩ := turn.reaches
      (page := page) (s := s) (is := i :: rest) (k := k)
      ⟨⟨[i], rfl, rfl⟩, by rw [hears_other page]; exact .same⟩ fits.reached
    exact .inr ⟨o, q, t, js, j, (reads_loud (reading around) syncs loud' pre).trans read, lands⟩

/-! ## A piece under a block of the library -/

/-- The rule changes the stack, or the reader changes `replaced`, and nothing is recorded. -/
theorem Syncs.restack {whole : Trace} {page : Page} {t t' : State} {k k' : Stack}
    {around inner : List Around} (h : Syncs whole page t k around) (r : Option Exit)
    (trace : t'.trace = t.trace) (fresh : t'.fresh = t.fresh) (aborted : t'.aborted = t.aborted)
    (noticed : t'.noticed = t.noticed) (errors : t'.errors = t.errors)
    (stack : t'.stack = fill page.owed k')
    (near : norm (surrounds r inner) = norm (Meaning.view none k')) :
    Syncs whole { page with replaced := r } t' k' inner :=
  ⟨trace ▸ h.left, fresh ▸ h.fresh, aborted ▸ h.canceled, noticed ▸ h.noticed,
    errors ▸ h.errors, stack, fresh ▸ h.owed, near⟩

/-- A scope gets one more release, in the machine and on the page. -/
theorem Syncs.own {whole : Trace} {page : Page} {t : State} {k : Stack} {around : List Around}
    (h : Syncs whole page t k around) {scope resource : Id} {cleanup : Prog}
    (used : scope < t.fresh) :
    Syncs whole { page with owed := (scope, resource, cleanup) :: page.owed }
      { t with stack := State.own scope ⟨some resource, cleanup⟩ t.stack } k around := by
  refine ⟨h.left, h.fresh, h.canceled, h.noticed, h.errors, ?_, fun o m => ?_, h.around⟩
  · dsimp only
    rw [h.stack, fill_own]
  · rcases List.mem_cons.mp m with rfl | m
    · exact used
    · exact h.owed o m

/-- The reader enters a block, and the piece in it fits. `frame` is what the block puts on the
stack, and `inner` is what surrounds the piece. The piece starts with `replaced` at `r`: that is
`none` under `part` and `callee`, and `page.replaced` in a plain `try`. -/
theorem Syncs.enters {page : Page} {s : State} {i : Input} {rest : List Input} {k : Stack}
    {around inner : List Around} {kind : Kind} {frame : Id → Frame} {p : Prog} {t : State}
    (h : Syncs (after (step i s) rest).trace page t k around) (r : Option Exit)
    (reached : ∃ p world, s = run p world) (moved : step i s = t.enter kind frame p)
    (fills : fill page.owed (frame t.fresh :: k) = frame t.fresh :: fill page.owed k)
    (near : norm (surrounds r inner) = norm (Meaning.view none (frame t.fresh :: k))) :
    ∃ page', enter kind page = .ok (t.fresh, page') ∧ page'.replaced = page.replaced ∧
      page'.owed = page.owed ∧ (step i s).mode = .run p ∧
      Fits { page' with replaced := r } (step i s) rest (frame t.fresh :: k) inner := by
  obtain ⟨q, read, s1, rep, owed⟩ := h.number
  have pre := pre_after (step i s) rest
  obtain ⟨q', read', s2, rep', owed'⟩ := s1.emit (e := .enter t.fresh kind)
    (by rw [moved] at pre ⊢; exact pre)
  have owed2 := owed'.trans owed
  refine ⟨q', ?_, rep'.trans rep, owed2, by rw [moved]; rfl, Syncs.fits ?_ reached⟩
  · unfold enter
    rw [bind_ok read, bind_ok read']
    rfl
  · refine s2.restack r ?_ ?_ ?_ ?_ ?_ ?_ near <;> rw [moved] <;> first
      | rfl
      | (rw [owed2, fills]; exact congrArg _ h.stack)

/-- What `part` gives a construct. The frame of the block is on top of the machine's stack again. -/
structure PartEnds (page : Page) (s : State) (is : List Input) (k : Stack) (inner : List Around)
    (out : Out) (page' : Page) (s' : State) (is' : List Input) : Prop where
  used : ∃ used, is = used ++ is' ∧ s' = after s used
  mode : s'.mode = .out out
  replaced : page'.replaced = page.replaced
  fits : Fits { page' with replaced := none } s' is' k inner
  allows : ∀ x, out = .leave x → Allows inner x

/-- A piece that starts under a block runs to its end, with any fuel that is large enough. -/
theorem Pieces.part {most : Nat} (ih : Pieces most) {p : Prog} {page : Page} {s : State}
    {is : List Input} {k : Stack} {inner : List Around} (short : is.length ≤ most)
    (mode : s.mode = .run p) (shuts : Shuts k)
    (fits : Fits { page with replaced := none } s is k inner) :
    ∃ n, ∀ m, n ≤ m → Stops (part (reads m inner p) page) ∨
      ∃ out page' s' is', part (reads m inner p) page = .ok (out, page') ∧
        PartEnds page s is k inner out page' s' is' := by
  obtain ⟨n, h⟩ := ih p inner _ s is k short mode fits
  refine ⟨n, fun m le => ?_⟩
  have h' : Reaches (reads m inner p) { page with replaced := none } s is k inner := by
    unfold Reaches
    rw [reads_reaches le h]
    exact h
  rcases partFits _ inner page s is k shuts fits.around h' with stops | ⟨o, q, t, js, r, rep, l⟩
  · exact .inl stops
  · exact .inr ⟨o, q, t, js, r, l.used, l.mode, rep, l.fits, l.allows⟩

/-- The step after a part: the frame is off the stack, and the block around it counts again. -/
theorem PartEnds.syncs {page page' : Page} {s s' : State} {is rest : List Input} {i : Input}
    {f : Frame} {k : Stack} {inner around : List Around} {out : Out}
    (h : PartEnds page s is (f :: k) inner out page' s' (i :: rest))
    (near : norm (surrounds page.replaced around) = norm (view none k))
    (loud : Loud (s'.hear i.cancel) (step i s')) :
    Syncs (after (step i s') rest).trace (hears page')
      { s'.hear i.cancel with stack := fill page'.owed k } k around := by
  obtain ⟨_, _, fresh, noticed, errors⟩ := hear_keeps s' i.cancel
  have outer : Syncs (after (step i s') rest).trace (hears { page' with replaced := none })
      { s'.hear i.cancel with stack := fill page'.owed k } k (surrounds page'.replaced around) :=
    h.fits.syncs (around' := surrounds page'.replaced around) loud rfl rfl fresh noticed errors rfl
      (by rw [h.replaced]; exact near)
  rw [hears_replaced] at outer
  refine ⟨outer.left, outer.fresh, outer.canceled, outer.noticed, outer.errors, outer.stack,
    outer.owed, ?_⟩
  rw [show (hears page').replaced = page'.replaced by rw [hears_other], h.replaced]
  exact near

/-- From the start of a construct to the step after its part. -/
theorem PartEnds.onward {page0 page page' q : Page} {s s' : State} {rest later : List Input}
    {i j : Input} {f : Frame} {k : Stack} {inner : List Around} {out : Out}
    (h : PartEnds page (step i s) rest (f :: k) inner out page' s' (j :: later))
    (first : page.replaced = page0.replaced) (last : q.replaced = page'.replaced) :
    Onward page0 s (i :: rest) k q (step j s') later k := by
  obtain ⟨used, rfl, state⟩ := h.used
  refine ⟨⟨i :: used ++ [j], by simp, ?_⟩, by rw [last, h.replaced, first]; exact .same⟩
  rw [state]
  exact (after_append (step i s) used [j]).symm

end Cringle.Tracked.Meaning
