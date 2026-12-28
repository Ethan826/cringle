import Std

namespace Cringle

/- Finite sequences of dependent steps. Each answer determines the rest
   of the block. This models the meaning of yield*, not a JS iterator. -/
inductive Block (F : Type → Type) (A : Type) : Type 1 where
  | done (value : A)
  | step {X : Type} (request : F X) (next : X → Block F A)

namespace Block
variable {F : Type → Type} {A B : Type}

def append (p : Block F A) (k : A → Block F B) : Block F B :=
  match p with
  | .done a => k a
  | .step x next => .step x (fun answer => append (next answer) k)

def run [Monad F] (p : Block F A) : F A :=
  match p with
  | .done a => pure a
  | .step x next => x >>= fun answer => run (next answer)

-- Extracting any suffix as a separate do block preserves the result.
theorem split [Monad F] [LawfulMonad F] (p : Block F A) (k : A → Block F B) :
    run (append p k) = (run p >>= fun a => run (k a)) := by
  induction p with
  | done a => simp [append, run]
  | step x next ih => simp [append, run, bind_assoc, ih]

theorem absent (next : A → Block Option B) :
    run (.step none next) = none := rfl

theorem failed {E : Type} (e : E) (next : A → Block (Except E) B) :
    run (.step (.error e) next) = .error e := rfl

end Block
end Cringle
