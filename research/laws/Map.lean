import Std

/- A candidate coherence rule for Cringle's type classes.
   Generic code can map directly or sequence a step that wraps its result.
   Both paths must agree for pure, total callbacks. -/
namespace Cringle

variable {F : Type → Type} [Monad F] {A B C : Type}

def mapViaFlatMap (f : A → B) (x : F A) : F B :=
  x >>= fun a => pure (f a)

variable [LawfulMonad F]

theorem agrees (f : A → B) (x : F A) :
    mapViaFlatMap f x = f <$> x := by
  simp [mapViaFlatMap]

theorem identity (x : F A) : mapViaFlatMap id x = x := by
  simp [agrees]

theorem composition (f : A → B) (g : B → C) (x : F A) :
    mapViaFlatMap g (mapViaFlatMap f x) = mapViaFlatMap (g ∘ f) x := by
  simp [agrees, Function.comp_def]

-- Lean's Option and Except model absence and a fixed error type respectively.
example (f : A → B) (x : Option A) :
    mapViaFlatMap f x = f <$> x := agrees f x

example {E : Type} (f : A → B) (x : Except E A) :
    mapViaFlatMap f x = f <$> x := agrees f x

end Cringle
