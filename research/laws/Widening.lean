import Program

namespace Cringle.Program

variable {Q : Type} {Answer : Q → Type} {E A B : Type}

/-- Widening an Option needs no choice of error. -/
def ofOption : Option A → Program Answer E A
  | none => .absent
  | some a => .done a

/-- Except models Result with a fixed error type. -/
def ofResult : Except E A → Program Answer E A
  | .error e => .failed e
  | .ok a => .done a

theorem ofOption_pure (a : A) :
    ofOption (pure a) = (.done a : Program Answer E A) := rfl

theorem ofResult_pure (a : A) :
    ofResult (pure a) = (.done a : Program Answer E A) := rfl

theorem ofOption_map (f : A → B) (x : Option A) :
    ofOption (f <$> x) = map f (ofOption x : Program Answer E A) := by
  cases x <;> rfl

theorem ofResult_map (f : A → B) (x : Except E A) :
    ofResult (f <$> x) = map f (ofResult x : Program Answer E A) := by
  cases x <;> rfl

theorem ofOption_bind (x : Option A) (k : A → Option B) :
    ofOption (x >>= k) = bind (ofOption x : Program Answer E A) (ofOption ∘ k) := by
  cases x <;> rfl

theorem ofResult_bind (x : Except E A) (k : A → Except E B) :
    ofResult (x >>= k) = bind (ofResult x : Program Answer E A) (ofResult ∘ k) := by
  cases x <;> rfl

theorem ofOption_injective :
    Function.Injective (ofOption : Option A → Program Answer E A) := by
  intro x y
  cases x <;> cases y <;> simp [ofOption]

theorem ofResult_injective :
    Function.Injective (ofResult : Except E A → Program Answer E A) := by
  intro x y
  cases x <;> cases y <;> simp [ofResult]

-- A successful value has one representation. No failure can stand for absence.
theorem ofOption_eq_ofResult_iff (x : Option A) (y : Except E A) :
    (ofOption x : Program Answer E A) = ofResult y ↔
      ∃ a, x = some a ∧ y = .ok a := by
  cases x <;> cases y <;> simp [ofOption, ofResult, eq_comm]

/-- Give absence a chosen domain error, leaving existing failures alone. -/
def onAbsent (e : E) : Program Answer E A → Program Answer E A
  | .done a => .done a
  | .absent => .failed e
  | .failed other => .failed other
  | .ask q next => .ask q (fun x => onAbsent e (next x))

-- Choosing the error at the Option boundary gives the same program.
theorem onAbsent_ofOption (e : E) (x : Option A) :
    onAbsent e (ofOption x : Program Answer E A) =
      ofResult (x.elim (.error e) Except.ok) := by
  cases x <;> rfl

theorem onAbsent_ofResult (e : E) (x : Except E A) :
    onAbsent e (ofResult x : Program Answer E A) = ofResult x := by
  cases x <;> rfl

-- Applying one policy to a whole block agrees with applying it to both parts,
-- including the rest of the block after every possible answer to a request.
theorem onAbsent_bind (e : E) (p : Program Answer E A) (k : A → Program Answer E B) :
    onAbsent e (bind p k) = bind (onAbsent e p) (onAbsent e ∘ k) := by
  induction p with
  | ask q next ih => simp [bind, onAbsent, ih]
  | _ => rfl

end Cringle.Program
