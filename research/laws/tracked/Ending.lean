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

/-- The code of a plain `finally` that cannot let a closing program go on: in a program that
is closing, it neither throws nor jumps. A request or a stop is refused there, and that ends
the `finally` without a throw. So it may ask, and in an ordinary run such a request may fail.
`mayThrow` says that a `catch` in the same `finally` is around the code. -/
inductive Calm : (mayThrow : Bool) → Prog → Prop
  | ret {t} v : Calm t (.ret v)
  | code {t} n : Calm t (.code n)
  | raise e : Calm true (.raise e)
  | stop {t} s : Calm t (.stop s)
  | host {t} : Calm t .host
  | ask {t} key v : Calm t (.ask key v)
  | acquire {t r} : (∀ v, Finite (r v)) → Calm t (.acquire r)
  | finalizer {t c} : Finite c → Calm t (.finalizer c)
  | bind {t p k} : Calm t p → (∀ v, Calm t (k v)) → Calm t (.bind p k)
  | call {t p} : Calm t p → Calm t (.call p)
  | handle {t} key {c p} : (∀ v, Calm t (c v)) → Calm t p → Calm t (.handle key c p)
  | recover {t} sel {p k} : Calm t p → (∀ s, Calm t (k s)) → Calm t (.recover sel p k)
  | tryCatch {t p k} : Calm true p → (∀ e, Calm t (k e)) → Calm t (.tryCatch p k)
  | tryFinally {t p c} : Calm t p → Calm t c → Calm t (.tryFinally p c .falls)
  | ensuring {t p c} : Calm t p → Finite c → Calm t (.ensuring p c)
  | scoped {t p} : Calm t p → Calm t (.scoped p)

/-- Whenever the program returns, the runner has looked for a cancellation. `asks` counts the
answer of a handler as such a look. -/
inductive Looks (asks : Bool) : Prog → Prop
  | raise e : Looks asks (.raise e)
  | stop s : Looks asks (.stop s)
  | host : Looks asks .host
  | ask key v : asks = true → Looks asks (.ask key v)
  | acquire r : Looks asks (.acquire r)
  | first {p} k : Looks asks p → Looks asks (.bind p k)
  | next p {k} : (∀ v, Looks asks (k v)) → Looks asks (.bind p k)
  | call {p} : Looks asks p → Looks asks (.call p)
  | handle key c {p} : Looks asks p → Looks asks (.handle key c p)
  | recover sel {p} k : Looks asks p → Looks asks (.recover sel p k)
  | tryCatch {p k} : Looks asks p → (∀ e, Looks asks (k e)) → Looks asks (.tryCatch p k)
  | tryFinally {p} c : Looks asks p → Looks asks (.tryFinally p c .falls)
  | ensuring p c : Looks asks (.ensuring p c)
  | scoped p : Looks asks (.scoped p)
  | forever p : Looks asks (.forever p)

/-- A program that may loop, and that a cancellation can end: each round of a loop meets
a checkpoint, and all cleanup and every clause is finite. A plain `finally` in a loop is
`Calm`, since another one could start the loop again after the close (F37).

With `asks`, the answer of a handler is enough as the checkpoint of a round. Then each plain
`finally` has to be `Calm`, also outside loops. In a generator that goes on after the close,
no answer is a checkpoint, and a handler in that generator still answers. So a loop that
starts there and only asks would never end (`Meets.revived`).

A clause with a loop is left out, since a cleanup may ask for it, and no cancellation
reaches a cleanup (`Meets.asksInCleanup`). `inLoop` says whether a loop is around it. -/
inductive Stoppable (asks : Bool) : (inLoop : Bool) → Prog → Prop
  | finite {p} : asks = false → Finite p → Stoppable asks false p
  | ret {l} v : Stoppable asks l (.ret v)
  | code {l} n : Stoppable asks l (.code n)
  | raise {l} e : Stoppable asks l (.raise e)
  | stop {l} s : Stoppable asks l (.stop s)
  | host {l} : Stoppable asks l .host
  | ask {l} key v : Stoppable asks l (.ask key v)
  | acquire {l r} : (∀ v, Finite (r v)) → Stoppable asks l (.acquire r)
  | finalizer {l c} : Finite c → Stoppable asks l (.finalizer c)
  | bind {l p k} :
      Stoppable asks l p → (∀ v, Stoppable asks l (k v)) → Stoppable asks l (.bind p k)
  | call {l p} : Stoppable asks l p → Stoppable asks l (.call p)
  | handle {l} key {c p} :
      (∀ v, Finite (c v)) → Stoppable asks l p → Stoppable asks l (.handle key c p)
  | recover {l} sel {p k} :
      Stoppable asks l p → (∀ s, Stoppable asks l (k s)) → Stoppable asks l (.recover sel p k)
  | tryCatch {l p k} :
      Stoppable asks l p → (∀ e, Stoppable asks l (k e)) → Stoppable asks l (.tryCatch p k)
  | tryFinally tail {p c} :
      asks = false → Stoppable asks false p → Finite c →
        Stoppable asks false (.tryFinally p c tail)
  | calmFinally {l p c} :
      Stoppable asks l p → Calm false c → Stoppable asks l (.tryFinally p c .falls)
  | ensuring {l p c} : Stoppable asks l p → Finite c → Stoppable asks l (.ensuring p c)
  | scoped {l p} : Stoppable asks l p → Stoppable asks l (.scoped p)
  | forever {l p} : Stoppable asks true p → Looks asks p → Stoppable asks l (.forever p)

/-- If every step of the host ends, the run of a finite program settles. So does that of a
program that loops, once the caller cancels (rule 8). -/
def Ends : Prop :=
  (∀ asks p, Stoppable asks false p → ∀ world : Nat → Input,
    (∀ n, (world n).reply ≠ .pending) → (∃ n, (world n).cancel.isSome) →
      ∃ n, (run p ((List.range n).map world)).mode matches .settled) ∧
  ∀ p, Finite p → ∀ world : Nat → Input, (∀ n, (world n).reply ≠ .pending) →
    ∃ n, (run p ((List.range n).map world)).mode matches .settled

end Cringle.Tracked
