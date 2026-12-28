import Step
/-! When a run ends, for C1a. A finite program ends if its steps do. One that loops ends
once the caller cancels, if each round of the loop meets a checkpoint. Nothing here is
proved. -/
namespace Cringle.Tracked

/-- A program without `forever`, so every block and clause in it can end. -/
inductive Finite : Prog → Prop
  | ret v : Finite (.ret v)
  | code n : Finite (.code n)
  | raise e : Finite (.raise e)
  | stop s : Finite (.stop s)
  | host : Finite .host
  | ask key v : Finite (.ask key v)
  | acquire {r} : (∀ v, Finite (r v)) → Finite (.acquire r)
  | finalizer {c} : Finite c → Finite (.finalizer c)
  | bind {p k} : Finite p → (∀ v, Finite (k v)) → Finite (.bind p k)
  | call {p} : Finite p → Finite (.call p)
  | handle key {c p} : (∀ v, Finite (c v)) → Finite p → Finite (.handle key c p)
  | recover sel {p k} : Finite p → (∀ s, Finite (k s)) → Finite (.recover sel p k)
  | tryCatch {p k} : Finite p → (∀ e, Finite (k e)) → Finite (.tryCatch p k)
  | tryFinally tail {p c} : Finite p → Finite c → Finite (.tryFinally p c tail)
  | ensuring {p c} : Finite p → Finite c → Finite (.ensuring p c)
  | scoped {p} : Finite p → Finite (.scoped p)

/-- Whenever the program returns, the runner has looked for a cancellation. -/
inductive Looks : Prog → Prop
  | raise e : Looks (.raise e)
  | stop s : Looks (.stop s)
  | host : Looks .host
  | acquire r : Looks (.acquire r)
  | first {p} k : Looks p → Looks (.bind p k)
  | next p {k} : (∀ v, Looks (k v)) → Looks (.bind p k)
  | call {p} : Looks p → Looks (.call p)
  | handle key c {p} : Looks p → Looks (.handle key c p)
  | recover sel {p} k : Looks p → Looks (.recover sel p k)
  | tryCatch {p k} : Looks p → (∀ e, Looks (k e)) → Looks (.tryCatch p k)
  | ensuring p c : Looks (.ensuring p c)
  | scoped p : Looks (.scoped p)
  | forever p : Looks (.forever p)

/-- A program that may loop, and that a cancellation can end: each round of a loop meets
a checkpoint, no loop has a plain `finally` (it could resume the loop, F37), and all
cleanup and every clause is finite. `inLoop` says whether a loop is around it. -/
inductive Stoppable : (inLoop : Bool) → Prog → Prop
  | finite {p} : Finite p → Stoppable false p
  | ret {l} v : Stoppable l (.ret v)
  | code {l} n : Stoppable l (.code n)
  | raise {l} e : Stoppable l (.raise e)
  | stop {l} s : Stoppable l (.stop s)
  | host {l} : Stoppable l .host
  | ask {l} key v : Stoppable l (.ask key v)
  | acquire {l r} : (∀ v, Finite (r v)) → Stoppable l (.acquire r)
  | finalizer {l c} : Finite c → Stoppable l (.finalizer c)
  | bind {l p k} : Stoppable l p → (∀ v, Stoppable l (k v)) → Stoppable l (.bind p k)
  | call {l p} : Stoppable l p → Stoppable l (.call p)
  | handle {l} key {c p} : (∀ v, Finite (c v)) → Stoppable l p → Stoppable l (.handle key c p)
  | recover {l} sel {p k} : Stoppable l p → (∀ s, Stoppable l (k s)) → Stoppable l (.recover sel p k)
  | tryCatch {l p k} : Stoppable l p → (∀ e, Stoppable l (k e)) → Stoppable l (.tryCatch p k)
  | tryFinally tail {p c} : Stoppable false p → Finite c → Stoppable false (.tryFinally p c tail)
  | ensuring {l p c} : Stoppable l p → Finite c → Stoppable l (.ensuring p c)
  | scoped {l p} : Stoppable l p → Stoppable l (.scoped p)
  | forever {l p} : Stoppable true p → Looks p → Stoppable l (.forever p)

/-- If every step of the host ends, the run of a finite program settles. So does that of a
program that loops, once the caller cancels (rule 8). -/
def Ends : Prop :=
  (∀ p, Stoppable false p → ∀ world : Nat → Input, (∀ n, (world n).reply ≠ .pending) →
    (∃ n, (world n).cancel.isSome) → ∃ n, (run p ((List.range n).map world)).mode matches .settled) ∧
  ∀ p, Finite p → ∀ world : Nat → Input, (∀ n, (world n).reply ≠ .pending) →
    ∃ n, (run p ((List.range n).map world)).mode matches .settled

end Cringle.Tracked
