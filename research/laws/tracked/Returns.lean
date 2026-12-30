import BlockNumbers
/-! What "this code ends" means for code in the middle of a run, and how the frames of a stack
pass that on. The proofs of C1e and C1d use it.

Code that starts on a stack ends if the machine gets back to that stack with an outcome, whatever
the world does, as long as every step of the host ends. By then the stack below may have changed in
two ways. A scope may owe more cleanup, and JavaScript may have replaced a close, so that some
frames now say who closes the rest. `Later` says that nothing else changed.

A clause does not see the handlers from the code that asked down to its own. So we say of code
that it ends below certain clauses, those that it can ask (`canAsk`). A clause then needs only
the clauses further down, and that list is shorter. -/
namespace Cringle.Tracked

/-! ## Whatever the world does -/

/-- The run gets to such a state, whatever the world does, if every step of the host ends. -/
inductive GetsTo (Q : State → Prop) : State → Prop
  | here {s : State} : Q s → GetsTo Q s
  | move {s : State} : (∀ i : Input, i.reply ≠ .pending → GetsTo Q (step i s)) → GetsTo Q s

theorem GetsTo.andThen {Q R : State → Prop} {s : State} (h : GetsTo Q s)
    (next : ∀ s, Q s → GetsTo R s) : GetsTo R s := by
  induction h with
  | here q => exact next _ q
  | move _ ih => exact .move ih

theorem GetsTo.mono {Q R : State → Prop} {s : State} (h : GetsTo Q s) (le : ∀ s, Q s → R s) :
    GetsTo R s := h.andThen fun s q => .here (le s q)

/-- What each step keeps is still true when the run gets there. -/
theorem GetsTo.keeping {Q I : State → Prop} (kept : ∀ i s, I s → I (step i s)) {s : State}
    (h : GetsTo Q s) (now : I s) : GetsTo (fun s => Q s ∧ I s) s := by
  induction h with
  | here q => exact .here ⟨q, now⟩
  | move _ ih => exact .move fun i answers => ih i answers (kept i _ now)

/-- For one world, there is a number of steps after which the run is there. -/
theorem GetsTo.reached {Q : State → Prop} {s : State} (h : GetsTo Q s) (world : Nat → Input)
    (answers : ∀ n, (world n).reply ≠ .pending) :
    ∃ n, Q (((List.range n).map world).foldl (fun s i => step i s) s) := by
  induction h generalizing world with
  | here q => exact ⟨0, q⟩
  | move _ ih =>
    obtain ⟨n, there⟩ := ih (world 0) (answers 0) (fun n => world (n + 1)) fun n => answers _
    refine ⟨n + 1, ?_⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    exact there

/-! ## The stack that the code gets back to -/

abbrev Clause := Val → Prog

/-- The clauses that code above this stack can ask, nearest first. While a clause runs, it sees
nothing down to its own handler (`hidden`), as in `seek`. -/
def canAsk : Option Id → Stack → List Clause
  | _, [] => []
  | none, .clause h :: k => canAsk (some h) k
  | none, .handle _ _ clause :: k => clause :: canAsk none k
  | some h', .handle h _ _ :: k => canAsk (if h = h' then none else some h') k
  | hidden, _ :: k => canAsk hidden k

/-- `EndsBelow clauses p` below says that `p` ends if it can ask these clauses. Here it is still any
relation, since `EndsBelow` is defined with this one. -/
abbrev Relation := List Clause → Prog → Prop

/-- One frame, later in the run. A scope may owe more, and all of that ends. -/
inductive LaterFrame (E : Relation) (clauses : List Clause) : Frame → Frame → Prop
  | same (f : Frame) : LaterFrame E clauses f f
  | owes (id : Id) (kind : Kind) (owed : List Job) {more : List Job} :
      (∀ job ∈ more, E clauses job.run) →
      LaterFrame E clauses (.guard id kind owed) (.guard id kind (more ++ owed))

/-- The same stack, later in the run. JavaScript may have replaced a close in it. -/
inductive Later (E : Relation) : Stack → Stack → Prop
  | nil : Later E [] []
  | frame {f f' : Frame} {k k' : Stack} :
      LaterFrame E (canAsk none k) f f' → Later E k k' → Later E (f :: k) (f' :: k')
  | closer (x : Exit) {k k' : Stack} : Later E k k' → Later E k (.closer x :: k')
  | closedCallee (x : Exit) {k k' : Stack} : Later E k k' → Later E k (.closedCallee x :: k')

/-- An outcome gets back to this stack. -/
structure Returns (E : Relation) (k : Stack) (s : State) : Prop where
  isOut : ∃ o, s.mode = .out o
  later : Later E k s.stack
  distinct : Distinct (namesIn s.stack) s.fresh

/-- One layer of `EndsBelow`: on each stack where the program can ask these clauses, it ends, and
what it gives to a scope is in `E`. -/
def EndsGiven (E : Relation) (clauses : List Clause) (p : Prog) : Prop :=
  ∀ s : State, Distinct (namesIn s.stack) s.fresh → s.mode = .run p →
    canAsk none s.stack = clauses → GetsTo (Returns E s.stack) s

/-- The program ends if it can ask these clauses, and so does all cleanup that it gives to a
scope, and all that this cleanup gives to one, and so on. It is the least relation with
`EndsGiven EndsBelow = EndsBelow`. -/
def EndsBelow (clauses : List Clause) (p : Prog) : Prop :=
  ∀ E : Relation, (∀ clauses p, EndsGiven E clauses p → E clauses p) → E clauses p

theorem LaterFrame.mono {E F : Relation} (le : ∀ clauses p, E clauses p → F clauses p)
    {clauses : List Clause} {f f' : Frame} (h : LaterFrame E clauses f f') :
    LaterFrame F clauses f f' := by
  cases h with
  | same => exact .same _
  | owes id kind owed more => exact .owes id kind owed fun job m => le _ _ (more job m)

theorem Later.mono {E F : Relation} (le : ∀ clauses p, E clauses p → F clauses p) {k k' : Stack}
    (h : Later E k k') : Later F k k' := by
  induction h with
  | nil => exact .nil
  | frame f _ ih => exact .frame (f.mono le) ih
  | closer x _ ih => exact .closer x ih
  | closedCallee x _ ih => exact .closedCallee x ih

theorem EndsGiven.mono {E F : Relation} (le : ∀ clauses p, E clauses p → F clauses p)
    {clauses : List Clause} {p : Prog} (h : EndsGiven E clauses p) : EndsGiven F clauses p :=
  fun s distinct mode sees => (h s distinct mode sees).mono fun _ back =>
    ⟨back.isOut, back.later.mono le, back.distinct⟩

theorem EndsBelow.intro {clauses : List Clause} {p : Prog} (h : EndsGiven EndsBelow clauses p) :
    EndsBelow clauses p :=
  fun E closed => closed _ _ (h.mono fun _ _ ends => ends E closed)

theorem EndsBelow.elim {clauses : List Clause} {p : Prog} (h : EndsBelow clauses p) :
    EndsGiven EndsBelow clauses p :=
  h (EndsGiven EndsBelow) fun _ _ ends => ends.mono fun _ _ => EndsBelow.intro

/-! ## Later stacks -/

theorem Later.refl {E : Relation} : ∀ k : Stack, Later E k k
  | [] => .nil
  | f :: k => .frame (.same f) (Later.refl k)

theorem canAsk_later {E : Relation} {k k' : Stack} (h : Later E k k') :
    ∀ hidden, canAsk hidden k' = canAsk hidden k := by
  induction h with
  | nil => exact fun _ => rfl
  | @frame f f' k k' frame _ ih =>
    intro hidden
    cases frame with
    | same => cases f <;> cases hidden <;> simp [canAsk, ih]
    | owes => cases hidden <;> simp [canAsk, ih]
  | closer x _ ih => intro hidden; cases hidden <;> simp [canAsk, ih]
  | closedCallee x _ ih => intro hidden; cases hidden <;> simp [canAsk, ih]

theorem LaterFrame.trans {E : Relation} {clauses : List Clause} {f g h : Frame}
    (a : LaterFrame E clauses f g) (b : LaterFrame E clauses g h) : LaterFrame E clauses f h := by
  cases a with
  | same => exact b
  | owes id kind owed more =>
    cases b with
    | same => exact .owes id kind owed more
    | owes _ _ _ more' =>
      rw [← List.append_assoc]
      exact .owes id kind owed fun job m => (List.mem_append.mp m).elim (more' job) (more job)

theorem Later.trans {E : Relation} {a b c : Stack} (h : Later E a b) (h' : Later E b c) :
    Later E a c := by
  induction h' generalizing a with
  | nil => exact h
  | closer x _ ih => exact .closer x (ih h)
  | closedCallee x _ ih => exact .closedCallee x (ih h)
  | @frame g g' k k' frame rest ih =>
    cases h with
    | frame first below =>
      exact .frame (first.trans (canAsk_later below none ▸ frame)) (ih below)
    | closer x below =>
      cases frame
      exact .closer x (ih below)
    | closedCallee x below =>
      cases frame
      exact .closedCallee x (ih below)

/-- JavaScript replaces a close. That only adds frames that say who closes the rest. -/
theorem later_remember {E : Relation} (x : Exit) : ∀ k : Stack, Later E k (remember x k)
  | [] => .closer x .nil
  | f :: k => by
    have ih := later_remember (E := E) x k
    cases f <;> first
      | exact .frame (.same _) ih
      | exact .frame (.same _) (.closedCallee x ih)
      | exact .closer x (Later.refl _)
      | exact Later.refl _

theorem own_elsewhere (scope : Id) (job : Job) (k : Stack) (none_ : scope ∉ namesIn k) :
    State.own scope job k = k := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    rw [namesIn_cons, List.mem_append, not_or] at none_
    unfold State.own at ih ⊢
    rw [List.map_cons, ih none_.2]
    cases f with
    | guard id kind =>
      have : id ≠ scope := fun same => none_.1 (by simp [Frame.name, same])
      cases kind <;> simp [this]
    | _ => rfl

/-- What a search of the stack finds, and which clauses can be asked from there. -/
theorem seek_finds {want : Frame → Bool} {f : Frame} {isCleanup : Bool} {k : Stack} :
    ∀ {hidden : Option Id} {fromCleanup : Bool},
      seek want fromCleanup hidden k = .found f isCleanup → want f = true ∧
        ∃ above below nearer, k = above ++ f :: below ∧
          canAsk hidden k = nearer ++ canAsk none (f :: below) := by
  induction k with
  | nil => intro _ _ h; simp [seek] at h
  | cons g k ih =>
    intro hidden fromCleanup h
    have deeper {hidden' : Option Id} {fromCleanup' : Bool}
        (h : seek want fromCleanup' hidden' k = .found f isCleanup)
        (sees : ∃ c, canAsk hidden (g :: k) = c ++ canAsk hidden' k) : want f = true ∧
          ∃ above below nearer, g :: k = above ++ f :: below ∧
            canAsk hidden (g :: k) = nearer ++ canAsk none (f :: below) := by
      obtain ⟨wanted, above, below, nearer, stack, clauses⟩ := ih h
      obtain ⟨c, sees⟩ := sees
      exact ⟨wanted, g :: above, below, c ++ nearer, by rw [stack]; rfl,
        by rw [sees, clauses, List.append_assoc]⟩
    unfold seek at h
    split at h
    · exact deeper h ⟨[], by cases hidden <;> rfl⟩
    · split at h
      · exact deeper h ⟨[], by cases hidden <;> rfl⟩
      · cases h
    · split at h
      · exact deeper h ⟨[], by cases hidden <;> rfl⟩
      · cases h
    · exact deeper h ⟨[], rfl⟩
    · exact deeper h ⟨[], rfl⟩
    · exact deeper h ⟨[], by cases g <;> first | rfl | simp_all⟩
    · split at h
      · rename_i wanted
        cases h
        exact ⟨wanted, [], k, [], rfl, rfl⟩
      · refine deeper h ?_
        cases g <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩ | simp_all

/-- A scope that the search finds owes one more piece of cleanup. -/
theorem later_own {E : Relation} {scope : Id} {job : Job} {owed : List Job} {above below : Stack}
    (once : (namesIn (above ++ .guard scope .scope owed :: below)).Nodup)
    (ends : E (canAsk none below) job.run) :
    Later E (above ++ .guard scope .scope owed :: below)
      (State.own scope job (above ++ .guard scope .scope owed :: below)) := by
  induction above with
  | nil =>
    have elsewhere : scope ∉ namesIn below := by
      simp only [List.nil_append, namesIn_cons, Frame.name] at once
      exact (List.nodup_cons.mp once).1
    have rest := own_elsewhere scope job below elsewhere
    unfold State.own at rest
    simp only [List.nil_append, State.own, List.map_cons, rest, ite_true]
    exact .frame (.owes scope .scope owed (more := [job]) (by simpa using ends)) (Later.refl _)
  | cons f above ih =>
    rw [List.cons_append, namesIn_cons] at once
    have different := (List.nodup_append.mp once).2.2
    have rest := ih (List.nodup_append.mp once).2.1
    have isIn : scope ∈ namesIn (above ++ .guard scope .scope owed :: below) := by
      simp [namesIn, Frame.name]
    have same : State.own scope job [f] = [f] := own_elsewhere scope job [f] fun m => by
      rw [namesIn_cons] at m
      exact different scope (by simpa [namesIn] using m) scope isIn rfl
    have split_ : State.own scope job (f :: (above ++ .guard scope .scope owed :: below)) =
        State.own scope job [f] ++
          State.own scope job (above ++ .guard scope .scope owed :: below) := by simp [State.own]
    rw [List.cons_append, split_, same]
    exact .frame (.same f) rest

/-- A clause sees what is below its own handler. -/
theorem canAsk_clause {id : Id} {key : Nat} {clause : Clause} {above below : Stack}
    (once : (namesIn (above ++ .handle id key clause :: below)).Nodup) :
    canAsk (some id) (above ++ .handle id key clause :: below) = canAsk none below := by
  induction above with
  | nil => simp [canAsk]
  | cons f above ih =>
    rw [List.cons_append, namesIn_cons] at once
    have rest := ih (List.nodup_append.mp once).2.1
    have different := (List.nodup_append.mp once).2.2
    rw [List.cons_append]
    cases f with
    | handle id' key' clause' =>
      have : id' ≠ id := different id' (by simp [Frame.name]) id (by simp [namesIn, Frame.name])
      simpa [canAsk, this] using rest
    | _ => simpa [canAsk] using rest

end Cringle.Tracked
