import Step
/-! When a run ends. C1e: a finite program ends if its steps do. C1d: a program that may loop ends
once the caller cancels, if its steps end and it is `Stoppable`. Each round of its loops then
meets a checkpoint, all cleanup and every clause is finite, and no plain `finally` is outside
those. C1e is proved in FiniteEnds.lean, and C1d in CanceledEnds.lean. -/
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

/-- If every step of the host ends, the run of a finite program settles. -/
def FiniteEnds : Prop :=
  ∀ p, Finite p → ∀ world : Nat → Input, (∀ n, (world n).reply ≠ .pending) →
    ∃ n, (run p ((List.range n).map world)).mode matches .settled

/-- C1e. It was the last part of C1a until 2026-12-29. -/
def C1e : Prop := FiniteEnds

/-- Whenever the program returns, the runner has looked for a cancellation (rule 8). -/
inductive Looks : Prog → Prop
  | raise e : Looks (.raise e)
  | stop s : Looks (.stop s)
  | host : Looks .host
  | ask key v : Looks (.ask key v)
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

/-- A program that a cancellation can end. It may loop, and each round of a loop meets a
checkpoint. All cleanup and every clause is finite.

It leaves out a program with a plain `finally` outside cleanup and clauses, since JavaScript
may start the loop again after the close (F37, F48). It leaves out a clause with a loop, since
a cleanup may ask for it, and no cancellation reaches a cleanup. -/
inductive Stoppable : Prog → Prop
  | ret v : Stoppable (.ret v)
  | code n : Stoppable (.code n)
  | raise e : Stoppable (.raise e)
  | stop s : Stoppable (.stop s)
  | host : Stoppable .host
  | ask key v : Stoppable (.ask key v)
  | acquire {r} : (∀ v, Finite (r v)) → Stoppable (.acquire r)
  | finalizer {c} : Finite c → Stoppable (.finalizer c)
  | bind {p k} : Stoppable p → (∀ v, Stoppable (k v)) → Stoppable (.bind p k)
  | call {p} : Stoppable p → Stoppable (.call p)
  | handle key {c p} : (∀ v, Finite (c v)) → Stoppable p → Stoppable (.handle key c p)
  | recover sel {p k} : Stoppable p → (∀ s, Stoppable (k s)) → Stoppable (.recover sel p k)
  | tryCatch {p k} : Stoppable p → (∀ e, Stoppable (k e)) → Stoppable (.tryCatch p k)
  | ensuring {p c} : Stoppable p → Finite c → Stoppable (.ensuring p c)
  | scoped {p} : Stoppable p → Stoppable (.scoped p)
  | forever {p} : Stoppable p → Looks p → Stoppable (.forever p)

/-- C1d. If every step of the host ends and the caller cancels, the run settles. -/
def C1d : Prop :=
  ∀ p, Stoppable p → ∀ world : Nat → Input,
    (∀ n, (world n).reply ≠ .pending) → (∃ n, (world n).cancel.isSome) →
      ∃ n, (run p ((List.range n).map world)).mode matches .settled

end Cringle.Tracked
