import CzeroTidy
/-! `ensuring` and `scoped` fit. -/
namespace Cringle.Tracked.Meaning

/-- The reader after the body of a block that cleans up. -/
def cleans (n : Nat) (around now : List Around) (kind : Kind)
    (owes : Id → Page → List (Option Id × Prog)) (id : Id) (out : Out) : Read Out :=
  hear >>= fun _ => noticeOut out >>= fun _ => atOnce (.clean id kind (why out)) >>= fun _ =>
    get >>= fun page => cleansUp id out (reads n (.cleanup :: now)) (owes id page) >>=
      fun errors => leavesBlock around id kind out errors

theorem heeds_cleans (n : Nat) (around now : List Around) (kind : Kind)
    (owes : Id → Page → List (Option Id × Prog)) (id : Id) (out : Out) :
    Heeds (cleans (n + 1) around now kind owes id out) := by
  refine Calm.heeds (Calm.bind ?_ fun _ => (calm_atOnce _).bind fun _ => calm_get.bind fun _ =>
    (calm_cleansUp (fun _ => calm_reads _ _ _) _).bind fun _ => calm_leavesBlock _ _ _ _ _)
  cases out
  · exact calm_pure _
  · exact calm_notice _
  · exact calm_pure _

/-- What the machine does when the body ends, before it says that it cleans up. -/
def caughtBy (t : State) : Out → State
  | .thrown no _ => t.notice no
  | _ => t

theorem pass_guard (t : State) (id : Id) (kind : Kind) (jobs : List Job) (out : Out) :
    t.pass out (.guard id kind jobs) =
      ((caughtBy t out).emit [.clean id kind (State.why out)]).tidy id kind jobs out [] := by
  cases out <;> rfl

theorem Syncs.caughtBy {whole : Trace} {page : Page} {t : State} {k : Stack}
    {around : List Around} (h : Syncs whole page t k around) {out : Out}
    (pre : (Meaning.caughtBy t out).trace <+: whole) :
    ∃ page', noticeOut out page = .ok ((), page') ∧
      Syncs whole page' (Meaning.caughtBy t out) k around ∧
      page'.replaced = page.replaced ∧ page'.owed = page.owed := by
  cases out with
  | thrown no e => exact h.notice pre
  | value | leave => exact ⟨page, rfl, h, rfl, rfl⟩

theorem pre_says (t : State) (e : Event) : t.trace <+: (t.emit [e]).trace := ⟨_, rfl⟩

theorem PartEnds.cleans {most : Nat} (ih : Pieces most) {page0 page1 page2 : Page}
    {s s2 : State} {i j : Input} {rest later : List Input} {k : Stack}
    {inner around : List Around} {out : Out} {id : Id} {kind : Kind} {js jobs : List Job}
    {owes : Id → Page → List (Option Id × Prog)}
    (ends : PartEnds page1 (step i s) rest (.guard id kind js :: k) inner out page2 s2
      (j :: later))
    (fixed : fill page2.owed (.guard id kind js :: k) =
      .guard id kind jobs :: fill page2.owed k)
    (same : ∀ q : Page, q.owed = page2.owed → owes id q = jobs.map fun j => (j.resource, j.run))
    (named : ∀ j ∈ jobs.tail, j.resource.isSome = true) (short : later.length ≤ most)
    (first : page1.replaced = page0.replaced)
    (near : norm (surrounds page0.replaced around) = norm (view none k))
    (allows : ∀ x, out = .leave x → Allows (surrounds page0.replaced around) x) :
    ∃ n, ∀ m, n ≤ m → Arrives (Meaning.cleans m around (surrounds page0.replaced around) kind
      owes id out) page2 page0 s (i :: rest) k around := by
  have moved := (step_pass ends.mode (ends.fits.stack.trans fixed) j).trans (pass_guard ..)
  have pre := pre_after (step j s2) later
  rw [congrArg State.trace moved] at pre
  have cleaned := (pre_tidy _ _ _ _ _ _).trans pre
  have loud : Loud (s2.hear j.cancel) (step j s2) := by
    have said := Loud.of (t := caughtBy { s2.hear j.cancel with stack := fill page2.owed k } out)
      (.clean id kind (State.why out)) (fun _ h => by cases h) (pre_tidy _ id kind jobs out [])
    rw [moved]
    cases out with
    | thrown no e =>
      exact Loud.noticed
        (state_notice { s2.hear j.cancel with stack := fill page2.owed k } no).1 said
    | value | leave => exact said
  have syncs := ends.syncs (around := around) (by rw [first]; exact near) loud
  obtain ⟨q, r, s3, rep, owed⟩ := syncs.caughtBy (out := out)
    ((pre_says _ _).trans cleaned)
  obtain ⟨q', r', s4, rep', owed'⟩ := s3.emit (e := .clean id kind (State.why out)) cleaned
  have rep2 : q'.replaced = page2.replaced :=
    rep'.trans (rep.trans (hears_keeps_replaced page2))
  have owed2 : q'.owed = page2.owed := owed'.trans (owed.trans (by rw [hears_other]))
  have back := rep2.trans (ends.replaced.trans first)
  obtain ⟨n, go⟩ := ih.tidies near jobs [] q' s2 j later _ named allows short ends.fits.reached
    back (ends.onward first rep2) s4 moved
  refine ⟨n, fun m le => .of_eq ?_ (go m le)⟩
  unfold Meaning.cleans
  have r'' : atOnce (.clean id kind (Meaning.why out)) q = .ok ((), q') := by
    cases out <;> exact r'
  rw [bind_ok (hear_eq page2), bind_ok r, bind_ok r'',
    bind_ok (show (get : Read Page) q' = .ok (q', q') from rfl), same q' owed2]
  rfl

theorem ensuringFits : EnsuringFits := by
  intro p cleanup
  refine next_block (fun m around now => enter .ensuring >>= fun id => part (reads m now p) >>=
      cleans m around now .ensuring (fun _ _ => [(none, cleanup)]) id)
    (fun _ _ => by rw [reads]; rfl) (fun t _ => ⟨_, [], rfl, fun _ h => by cases h⟩) ?_
  intro most ih page page0 s i rest k around short reached rep moved syncs
  have near : norm (surrounds page0.replaced around) = norm (view none k) := rep ▸ syncs.around
  rw [rep]
  refine ih.block (kind := .ensuring) (frame := (.guard · .ensuring [⟨none, cleanup⟩])) (p := p)
    (fun _ => surrounds page0.replaced around)
    (fun m => cleans m around (surrounds page0.replaced around) .ensuring
      (fun _ _ => [(none, cleanup)]))
    (fun m => heeds_cleans m _ _ _ _) short reached syncs moved rfl (fun _ => rfl) near ?_
  intro out page1 page2 s2 j later short2 first ends
  exact ends.cleans ih rfl (fun _ _ => rfl) (fun _ h => by cases h) short2 (first.trans rep) near
    ends.allows

/-! ## The scope -/

/-- What the page says that a scope has to release. -/
def scopeOwes (id : Id) (page : Page) : List (Option Id × Prog) :=
  (page.owed.filter (·.1 = id)).map fun (_, r, c) => (some r, c)

theorem scopeOwes_jobs (id : Id) (page : Page) :
    scopeOwes id page = (jobsOf id page.owed).map fun j => (j.resource, j.run) := by
  unfold scopeOwes jobsOf
  rw [List.map_map]
  rfl

theorem jobsOf_named (id : Id) (owed : List (Id × Id × Prog)) :
    ∀ j ∈ (jobsOf id owed).tail, j.resource.isSome = true := by
  intro j m
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail m)
  rfl

theorem jobsOf_fresh {owed : List (Id × Id × Prog)} {id : Id} (old : ∀ o ∈ owed, o.1 < id) :
    jobsOf id owed = [] := by
  have none_ : owed.filter (·.1 = id) = [] := by
    refine List.filter_eq_nil_iff.mpr fun o m => ?_
    rw [decide_eq_true_eq]
    exact Nat.ne_of_lt (old o m)
  unfold jobsOf
  rw [none_, List.map_nil]

theorem fill_scope (owed : List (Id × Id × Prog)) (id : Id) (js : List Job) (k : Stack) :
    fill owed (.guard id .scope js :: k) = .guard id .scope (jobsOf id owed) :: fill owed k :=
  rfl

theorem view_guard_scope (id : Id) (js : List Job) (k : Stack) :
    view none (.guard id .scope js :: k) = .scope id :: view none k := by
  rw [view]

theorem shuts_scope (id : Id) (js : List Job) (k : Stack) : Shuts (.guard id .scope js :: k) :=
  fun _ => rfl

theorem allows_scope {id : Id} {around : List Around} {x : Exit}
    (h : Allows (.scope id :: around) x) : Allows around x := by
  simpa only [Allows] using h

/-- The reader at a scope. -/
def scopeReads (p : Prog) (m : Nat) (around now : List Around) : Read Out :=
  enter .scope >>= fun id => part (reads m (.scope id :: now) p) >>=
    cleans m around now .scope scopeOwes id

theorem reads_scope (p : Prog) (n : Nat) (around : List Around) :
    reads (n + 1) around (.scoped p) = opening (here around >>= scopeReads p n around) := by
  rw [reads]
  rfl

theorem scope_ends {most : Nat} (ih : Pieces most) {page0 page1 page2 : Page}
    {s s2 : State} {i j : Input} {rest later : List Input} {k : Stack}
    {around : List Around} {out : Out} {id : Id}
    (ends : PartEnds page1 (step i s) rest (.guard id .scope [] :: k)
      (.scope id :: surrounds page0.replaced around) out page2 s2 (j :: later))
    (short : later.length ≤ most) (first : page1.replaced = page0.replaced)
    (near : norm (surrounds page0.replaced around) = norm (view none k)) :
    ∃ n, ∀ m, n ≤ m → Arrives (cleans m around (surrounds page0.replaced around) .scope
      scopeOwes id out) page2 page0 s (i :: rest) k around :=
  ends.cleans ih (jobs := jobsOf id page2.owed) (fill_scope _ _ _ _)
    (fun q same => by rw [scopeOwes_jobs, same]) (jobsOf_named _ _) short first near
    (fun x left => allows_scope (ends.allows x left))

theorem scope_block {most : Nat} (ih : Pieces most) (p : Prog) {page page0 : Page} {s : State}
    {i : Input} {rest : List Input} {k : Stack} {around : List Around}
    (short : rest.length ≤ most) (reached : ∃ p world, s = run p world)
    (rep : page.replaced = page0.replaced)
    (moved : step i s = (s.hear i.cancel).enter .scope (.guard · .scope []) p)
    (syncs : Syncs (after (step i s) rest).trace page (s.hear i.cancel) k around) :
    ∃ n, ∀ m, n ≤ m → Arrives (scopeReads p m around (surrounds page.replaced around)) page
      page0 s (i :: rest) k around := by
  have near : norm (surrounds page0.replaced around) = norm (view none k) := rep ▸ syncs.around
  rw [rep]
  unfold scopeReads
  refine ih.block (kind := .scope) (frame := (.guard · .scope [])) (p := p)
    (t := s.hear i.cancel) (fun id => .scope id :: surrounds page0.replaced around)
    (fun m => cleans m around (surrounds page0.replaced around) .scope scopeOwes)
    (fun m => heeds_cleans m _ _ _ _) short reached syncs moved ?_ (shuts_scope _ _ _) ?_ ?_
  · rw [fill_scope, jobsOf_fresh syncs.owed]
  · rw [view_guard_scope]
    exact norm_cons near _
  · intro out page1 page2 s2 j later short2 first ends
    exact scope_ends ih ends short2 (first.trans rep) near

theorem loud_scope (p : Prog) (t : State) (b : Option Err) : Loud t (t.begin b (.scoped p)) :=
  ⟨_, [], rfl, fun _ h => by cases h⟩

theorem scopedFits : ScopedFits := fun p =>
  next_block (scopeReads p) (reads_scope p) (loud_scope p)
    fun _ ih _ _ _ _ _ _ _ short reached rep moved syncs =>
      scope_block ih p short reached rep moved syncs

end Cringle.Tracked.Meaning
