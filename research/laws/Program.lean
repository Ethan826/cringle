import Std

namespace Cringle

/-- Q identifies a request including its arguments. Its answer type can
depend on the request. Absence and failure have no continuation. -/
inductive Program {Q : Type} (Answer : Q → Type) (E A : Type) where
  | done (value : A)
  | absent
  | failed (error : E)
  | ask (q : Q) (next : Answer q → Program Answer E A)

namespace Program
variable {Q : Type} {Answer : Q → Type} {E A B C : Type}

def bind (p : Program Answer E A) (k : A → Program Answer E B) : Program Answer E B :=
  match p with
  | .done a => k a
  | .absent => .absent
  | .failed e => .failed e
  | .ask q next => .ask q (fun x => bind (next x) k)

def map (f : A → B) (p : Program Answer E A) : Program Answer E B :=
  bind p (fun a => .done (f a))

theorem done_bind (a : A) (k : A → Program Answer E B) :
    bind (.done a) k = k a := rfl

theorem bind_done (p : Program Answer E A) : bind p done = p := by
  induction p with
  | ask q next ih => simp [bind, ih]
  | _ => rfl

theorem bind_assoc (p : Program Answer E A) (k : A → Program Answer E B)
    (h : B → Program Answer E C) :
    bind (bind p k) h = bind p (fun a => bind (k a) h) := by
  induction p with
  | ask q next ih => simp [bind, ih]
  | _ => rfl

end Program
end Cringle
