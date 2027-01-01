import NoErrorIsLost
/-! The errors at the end of a run are in the order in which the library caught them, and each is
there once. So a reader that looks each caught error up finds the machine's list. -/
namespace Cringle.Tracked

/-! ## The library catches an error once -/

theorem order_notice {s : State} (h : s.noticed.Nodup) (no : Nat) :
    (s.notice no).noticed.Nodup := by
  unfold State.notice
  split
  · exact h
  · rename_i new
    have new : no ∉ s.noticed := by simpa using new
    refine List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun a ma b mb e => new ?_⟩
    rw [List.mem_singleton] at mb
    rw [← mb, ← e]
    exact ma

theorem order_note {s : State} (h : s.noticed.Nodup) (es : List (Nat × Err)) :
    (s.note es).noticed.Nodup := by
  have all : ∀ (es : List (Nat × Err)) (s : State), s.noticed.Nodup →
      (es.foldl (fun s e => s.notice e.1) s).noticed.Nodup := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (order_notice h e.1)
  exact all es s h

theorem order_refuse {s : State} (h : s.noticed.Nodup) (x : Exit) :
    (s.refuse x).noticed.Nodup := by
  have noted := order_note
    (s := { s with fresh := s.fresh + 1 }.emit [.raised s.fresh .refused .library]) h
    [(s.fresh, .refused)]
  unfold State.refuse State.leave
  exact noted

theorem order_endEarly {s : State} (h : s.noticed.Nodup) (x : Exit) :
    (s.endEarly x).noticed.Nodup := by
  have noted := order_note
    (s := { s with fresh := s.fresh + 1 }.emit [.raised s.fresh .endedEarly .library]) h
    [(s.fresh, .endedEarly)]
  unfold State.endEarly State.leave
  exact noted

theorem order_look {s : State} (h : s.noticed.Nodup) (o : Out) : (s.look o).noticed.Nodup := by
  unfold State.look
  split <;> exact h

theorem order_start {s : State} (h : s.noticed.Nodup) (breaks : Option Err)
    (opens : Option (Id × (Val → Prog))) (by_ : By) :
    (s.start breaks opens by_).noticed.Nodup := by
  unfold State.start
  split
  · exact order_refuse h _
  · exact order_look h _
  · exact h
  · exact h

theorem order_unanswered {s : State} (h : s.noticed.Nodup) : s.unanswered.noticed.Nodup := by
  unfold State.unanswered
  split
  · exact order_start h _ _ _
  · exact h

theorem order_stop {s : State} (h : s.noticed.Nodup) (reason : Stop) :
    (s.stop reason).noticed.Nodup := by
  unfold State.stop
  dsimp only
  split
  · exact order_refuse h _
  all_goals exact h

theorem order_ask {s : State} (h : s.noticed.Nodup) (key : Nat) (v : Val) :
    (s.ask key v).noticed.Nodup := by
  unfold State.ask
  dsimp only
  split
  · exact order_refuse h _
  · exact h
  · exact order_unanswered h

theorem order_reserve {s : State} (h : s.noticed.Nodup) {next : Id → State}
    (goes : ∀ id, (next id).noticed.Nodup) : (s.reserve next).noticed.Nodup := by
  unfold State.reserve
  dsimp only
  split
  · exact order_refuse h _
  · exact goes _
  · exact order_unanswered h

theorem order_begin {s : State} (h : s.noticed.Nodup) (breaks : Option Err) (p : Prog) :
    (s.begin breaks p).noticed.Nodup := by
  cases p with
  | stop reason => exact order_stop h reason
  | host => exact order_start h _ _ _
  | ask key v => exact order_ask h key v
  | acquire release => exact order_reserve h fun _ => order_start h _ _ _
  | finalizer cleanup => exact order_reserve h fun _ => h
  | _ => exact h

theorem order_answer {s : State} (h : s.noticed.Nodup) (id : Id)
    (opens : Option (Id × (Val → Prog))) (reply : Reply) :
    (s.answer id opens reply).noticed.Nodup := by
  unfold State.answer
  split
  · exact h
  · dsimp only
    split <;> (refine order_look ?_ _; exact h)
  · dsimp only
    split
    · split <;> (refine order_look ?_ _; exact h)
    · exact h

/-! ## Blocks end -/

theorem order_endBlock {s : State} (h : s.noticed.Nodup) (o : Out) :
    (s.endBlock o).noticed.Nodup := by
  unfold State.endBlock
  split
  · exact order_endEarly h _
  · exact order_endEarly (order_note h _) _
  · exact order_look h _

theorem order_finish {s : State} (h : s.noticed.Nodup) (o : Out) (errors : List (Nat × Err)) :
    (s.finish o errors).noticed.Nodup := by
  unfold State.finish
  split
  · dsimp only
    split
    · exact order_look (order_note h _) _
    · refine order_endBlock ?_ _
      exact h
  · exact order_endBlock h _

theorem order_tidy {s : State} (h : s.noticed.Nodup) (id : Id) (kind : Kind) (owed : List Job)
    (o : Out) (errors : List (Nat × Err)) : (s.tidy id kind owed o errors).noticed.Nodup := by
  cases owed with
  | nil =>
    refine order_finish ?_ _ _
    exact h
  | cons job rest => exact h

theorem order_endFinally {s : State} (h : s.noticed.Nodup) (id : Id) (o : Out) (tail : Tail)
    (result : Out) : (s.endFinally id o tail result).noticed.Nodup := by
  unfold State.endFinally
  dsimp only
  cases result <;> cases tail <;> exact h

theorem order_recovered {s : State} (h : s.noticed.Nodup) (id : Id) (reason : Stop)
    (pick : Pick) (next : Stop → Prog) :
    (s.recovered id reason pick next).noticed.Nodup := by
  unfold State.recovered
  dsimp only
  split
  · refine order_endBlock ?_ _
    exact h
  · refine order_endEarly ?_ _
    exact h
  · refine order_look ?_ _
    exact h
  · exact h

theorem order_pass {s : State} (h : s.noticed.Nodup) (o : Out) (f : Frame) :
    (s.pass o f).noticed.Nodup := by
  unfold State.pass
  dsimp only
  split
  case h_3 =>
    split
    · exact order_recovered h _ _ _ _
    · exact h
  case h_16 =>
    refine order_tidy ?_ _ _ _ _ _
    cases o with
    | thrown no e => exact order_notice h no
    | _ => exact h
  case h_8 | h_9 =>
    refine order_look ?_ _
    exact h
  case h_12 => exact order_endFinally h _ _ _ _
  case h_14 =>
    unfold State.leave
    exact order_note h _
  case h_17 =>
    refine order_tidy ?_ _ _ _ _ _
    exact order_notice h _
  case h_18 =>
    refine order_tidy ?_ _ _ _ _ _
    exact order_note h _
  case h_19 => exact order_tidy h _ _ _ _ _
  all_goals exact h

theorem order_hear {s : State} (h : s.noticed.Nodup) (c : Option Err) :
    (s.hear c).noticed.Nodup := by
  unfold State.hear
  split <;> exact h

theorem order_step {s : State} (h : s.noticed.Nodup) (i : Input) :
    (step i s).noticed.Nodup := by
  have heard := order_hear h i.cancel
  unfold step
  split
  · exact h
  · split
    · exact order_look heard _
    · exact h
  · exact order_begin heard _ _
  · exact order_answer heard _ _ _
  · dsimp only
    split
    · exact heard
    · refine order_pass ?_ _ _
      exact heard

theorem order_once (p : Prog) (world : List Input) : (run p world).noticed.Nodup := by
  have all : ∀ (world : List Input) (s : State), s.noticed.Nodup →
      (world.foldl (fun s i => step i s) s).noticed.Nodup := by
    intro world
    induction world with
    | nil => exact fun _ h => h
    | cons i world ih => exact fun s h => ih _ (order_step h i)
  exact all world (start p) List.Pairwise.nil

/-! ## A sorted list is known by its members -/

theorem order_places : ∀ {l : List Nat}, l.Nodup →
    l.Pairwise fun a b => l.idxOf a < l.idxOf b
  | [], _ => .nil
  | a :: l, h => by
    obtain ⟨out, once⟩ := List.nodup_cons.mp h
    have later (b : Nat) (m : b ∈ l) : (a :: l).idxOf b = l.idxOf b + 1 := by
      have other : a ≠ b := fun e => out (e ▸ m)
      simp [List.idxOf_cons, other]
    have first_ : (a :: l).idxOf a = 0 := by simp
    refine List.pairwise_cons.mpr ⟨fun b m => ?_, ?_⟩
    · rw [later b m, first_]
      exact Nat.succ_pos _
    · refine List.Pairwise.imp_of_mem (fun {x y} mx my lt => ?_) (order_places once)
      rw [later x mx, later y my]
      exact Nat.succ_lt_succ lt

theorem order_same {noticed : List Nat} : ∀ {a b : List (Nat × Err)}, InOrder noticed a →
    InOrder noticed b → (∀ e, e ∈ a ↔ e ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, m => by cases (m y).mpr List.mem_cons_self
  | x :: _, [], _, _, m => by cases (m x).mp List.mem_cons_self
  | x :: a, y :: b, ha, hb, m => by
    obtain ⟨ax, ha'⟩ := List.pairwise_cons.mp ha
    obtain ⟨yb, hb'⟩ := List.pairwise_cons.mp hb
    have same : x = y := by
      rcases List.mem_cons.mp ((m x).mp List.mem_cons_self) with e | mx
      · exact e
      rcases List.mem_cons.mp ((m y).mpr List.mem_cons_self) with e | my
      · exact e.symm
      exact absurd (Nat.lt_trans (yb x mx) (ax y my)) (Nat.lt_irrefl _)
    subst same
    have rest : ∀ e, e ∈ a ↔ e ∈ b := by
      intro e
      constructor
      · intro me
        rcases List.mem_cons.mp ((m e).mp (List.mem_cons_of_mem _ me)) with rfl | h
        · exact absurd (ax _ me) (Nat.lt_irrefl _)
        · exact h
      · intro me
        rcases List.mem_cons.mp ((m e).mpr (List.mem_cons_of_mem _ me)) with rfl | h
        · exact absurd (yb _ me) (Nat.lt_irrefl _)
        · exact h
    rw [order_same ha' hb' rest]

theorem order_number {noticed : List Nat} {a b : Nat × Err} : ∀ {l : List (Nat × Err)},
    InOrder noticed l → a ∈ l → b ∈ l → a.1 = b.1 → a = b
  | c :: l, h, ma, mb, e => by
    obtain ⟨first_, rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ma with rfl | ma' <;> rcases List.mem_cons.mp mb with rfl | mb'
    · rfl
    · have lt := first_ b mb'
      rw [e] at lt
      exact absurd lt (Nat.lt_irrefl _)
    · have lt := first_ a ma'
      rw [e] at lt
      exact absurd lt (Nat.lt_irrefl _)
    · exact order_number rest ma' mb' e

theorem order_found {noticed : List Nat} {listed errors : List (Nat × Err)}
    (once : noticed.Nodup) (caught : Caught noticed errors) (sorted : InOrder noticed errors)
    (same : listed.Perm errors) :
    (noticed.filterMap fun no => listed.find? (·.1 = no)) = errors := by
  have number {no : Nat} {e : Nat × Err} (h : listed.find? (·.1 = no) = some e) : e.1 = no := by
    simpa using List.find?_some h
  refine order_same (noticed := noticed) ?_ sorted fun e => ?_
  · refine List.pairwise_filterMap.mpr ((order_places once).imp fun {x y} lt a ha b hb => ?_)
    rw [number ha, number hb]
    exact lt
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨no, _, h⟩
      exact same.mem_iff.mp (List.mem_of_find?_eq_some h)
    · intro me
      refine ⟨e.1, caught e me, ?_⟩
      cases h : listed.find? (·.1 = e.1) with
      | none =>
        have := List.find?_eq_none.mp h e (same.mem_iff.mpr me)
        simp at this
      | some e' =>
        have me' := same.mem_iff.mp (List.mem_of_find?_eq_some h)
        rw [order_number sorted me' me (number h)]

/-- The reader lists the errors in the order in which the machine keeps them. -/
theorem order_settled {s : State} (reached : ∃ p world, s = run p world) {o : Out}
    (mode : s.mode = .out o) {listed : List (Nat × Err)} (same : listed.Perm s.errors) :
    (s.noticed.filterMap fun no => listed.find? (·.1 = no)) = s.errors := by
  obtain ⟨p, world, rfl⟩ := reached
  have told := ((lasts_run p world).keeps (by rw [mode]; intro h; cases h)).1.accounts
  exact order_found (order_once p world) told.notedCaught told.ordered same

end Cringle.Tracked

