import CzeroShape
/-! Questions of the reader do not see past the first barrier, and `view` answers what `seek`
answers. -/
namespace Cringle.Tracked.Meaning

/-- Each kind of frame, with the kinds of exit and of guard that `view` tells apart. -/
macro "each_frame " f:ident : tactic => `(tactic| rcases $f:ident with
  _ | _ | _ | _ | _ | _ | _ | ⟨_, _ | _ | _, _⟩ | _ | _ | _ | ⟨_, _ | _ | _ | _ | _ | _ | _, _⟩ | _)

@[simp] theorem barrier_handler {id key clause} :
    (Around.handler id key clause).isBarrier = false := rfl
@[simp] theorem barrier_recovery {id s} : (Around.recovery id s).isBarrier = false := rfl
@[simp] theorem barrier_scope {id} : (Around.scope id).isBarrier = false := rfl
@[simp] theorem barrier_cleanup : Around.cleanup.isBarrier = true := rfl
@[simp] theorem barrier_closing {x} : (Around.closing x).isBarrier = true := rfl

theorem norm_barrier {a : Around} (h : a.isBarrier = true) (rest : List Around) :
    norm (a :: rest) = a :: rest.filter (!·.isBarrier) := by simp [norm, h]

theorem norm_plain {a : Around} (h : a.isBarrier = false) (rest : List Around) :
    norm (a :: rest) = a :: norm rest := by simp [norm, h]

theorem filter_norm (a : List Around) :
    (norm a).filter (!·.isBarrier) = a.filter (!·.isBarrier) := by
  induction a with
  | nil => rfl
  | cons f a ih => cases h : f.isBarrier <;> simp [norm, h, ih, List.filter_filter]

/-- Equal surroundings stay equal below one more. -/
theorem norm_cons {a b : List Around} (h : norm a = norm b) (f : Around) :
    norm (f :: a) = norm (f :: b) := by
  cases hf : f.isBarrier
  · rw [norm_plain hf, norm_plain hf, h]
  · rw [norm_barrier hf, norm_barrier hf, ← filter_norm a, h, filter_norm]

theorem norm_norm (a : List Around) : norm (norm a) = norm a := by
  induction a with
  | nil => rfl
  | cons f a ih =>
    cases hf : f.isBarrier
    · rw [norm_plain hf, norm_plain hf, ih]
    · rw [norm_barrier hf, norm_barrier hf, List.filter_filter]; simp

theorem forbids_norm (a : List Around) : forbids (norm a) = forbids a := by
  induction a with
  | nil => rfl
  | cons f a ih => cases f <;> simp [norm, forbids, ih]

theorem isOpen_norm (a : List Around) : isOpen (norm a) = isOpen a := by
  induction a with
  | nil => rfl
  | cons f a ih => cases f <;> simp_all [norm, isOpen]

theorem takerOf_norm (s : Stop) (a : List Around) : takerOf s (norm a) = takerOf s a := by
  induction a with
  | nil => rfl
  | cons f a ih => cases f <;> simp [norm, takerOf, ih]

theorem allows_norm (x : Exit) (a : List Around) : Allows (norm a) x ↔ Allows a x := by
  induction a with
  | nil => rfl
  | cons f a ih => cases f <;> simp [norm, Allows, ih]

theorem scopeOf_filter (a : List Around) :
    scopeOf true (a.filter (!·.isBarrier)) = scopeOf true a := by
  induction a with
  | nil => rfl
  | cons f a ih => cases f <;> simp [scopeOf, ih]

theorem scopeOf_norm (a : List Around) : scopeOf false (norm a) = scopeOf false a := by
  induction a with
  | nil => rfl
  | cons f a ih => cases f <;> simp [norm, scopeOf, ih, scopeOf_filter]

/-- Two answers about a handler say the same: the same clause, in equal surroundings. -/
def SameFound : Found (Id × (Val → Prog) × List Around) →
    Found (Id × (Val → Prog) × List Around) → Prop
  | .found (id, clause, a), .found (id', clause', b) =>
    id = id' ∧ clause = clause' ∧ norm a = norm b
  | .nobody, .nobody => True
  | .forbidden x, .forbidden y => x = y
  | _, _ => False

theorem SameFound.trans {a b c : Found (Id × (Val → Prog) × List Around)} (h : SameFound a b)
    (h' : SameFound b c) : SameFound a c := by
  cases a <;> cases b <;> cases c <;> simp_all [SameFound]

theorem SameFound.symm {a b : Found (Id × (Val → Prog) × List Around)} (h : SameFound a b) :
    SameFound b a := by
  cases a <;> cases b <;> simp_all [SameFound]

theorem handlerOf_filter (key : Nat) (a : List Around) :
    SameFound (handlerOf key true (a.filter (!·.isBarrier))) (handlerOf key true a) := by
  induction a with
  | nil => trivial
  | cons f a ih =>
    cases f with
    | handler id key' clause =>
      by_cases h : key = key'
      · simp [handlerOf, h, SameFound, norm, List.filter_filter]
      · simpa [handlerOf, h] using ih
    | _ => simpa [handlerOf] using ih

theorem handlerOf_norm (key : Nat) (a : List Around) :
    SameFound (handlerOf key false (norm a)) (handlerOf key false a) := by
  induction a with
  | nil => trivial
  | cons f a ih =>
    cases f with
    | handler id key' clause =>
      by_cases h : key = key'
      · simp [norm, handlerOf, h, SameFound, norm_norm]
      · simpa [norm, handlerOf, h] using ih
    | cleanup => simpa [norm, handlerOf] using handlerOf_filter key a
    | closing x => simp [norm, handlerOf, SameFound]
    | _ => simpa [norm, handlerOf] using ih

/-! ## The view of a stack and `seek` -/

theorem view_open (k : Stack) : ∀ hidden, isOpen (view hidden k) = isFree k := by
  induction k with
  | nil => intro hidden; cases hidden <;> rfl
  | cons f k ih =>
    intro hidden
    each_frame f <;> cases hidden <;> simp_all [view, isOpen, isFree]

/-- The machine finds an exit that forbids everything exactly where the reader does. -/
theorem view_forbids (k : Stack) : ∀ hidden,
    seek (fun _ => false) false hidden k =
      match forbids (view hidden k) with
      | some x => .refused x
      | none => seek (fun _ => false) false hidden k := by
  induction k with
  | nil => intro hidden; cases hidden <;> rfl
  | cons f k ih =>
    intro hidden
    each_frame f <;> cases hidden <;> first
      | rfl
      | exact ih _
      | (simp only [view, seek, Bool.false_eq_true, ite_false]; exact ih _)

theorem seek_cleanup (want : Frame → Bool) (k : Stack) : ∀ hidden x,
    seek want true hidden k ≠ .refused x := by
  induction k with
  | nil => intro hidden x; cases hidden <;> simp [seek]
  | cons f k ih =>
    intro hidden x
    each_frame f <;> cases hidden <;>
      simp only [seek, ite_true] <;> (try split) <;> first | exact ih _ _ | simp

theorem view_allowed (k : Stack) : ∀ hidden, forbids (view hidden k) = none →
    ∀ x, seek (fun _ => false) false hidden k ≠ .refused x := by
  induction k with
  | nil => intro hidden _ x; cases hidden <;> simp [seek]
  | cons f k ih =>
    intro hidden h x
    each_frame f <;> cases hidden <;> first
      | exact ih _ h x
      | exact seek_cleanup _ _ _ _
      | (simp only [seek, Bool.false_eq_true, ite_false]; exact ih _ h x)
      | exact absurd h (by simp [view, forbids])

end Cringle.Tracked.Meaning
