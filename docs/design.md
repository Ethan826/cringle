# Cringle version 1 design

**Second draft of 2026-12-27. Ethan has not approved it.** It replaces the
first draft, which left out effect tracking. The code in
[sketch/tracked](../sketch/tracked/README.md) follows the ten numbered rules, and its
tests run on Bun and Node.

## The main idea

A program's type lists its effects. Every supported way to stop, to reach the
outside world, to wait or to hold something open adds an entry. A handler
removes an entry and adds whatever it needs itself. A runner accepts a program
only if it can perform every entry that is left.

```ts
const greet = gen(function* greet() {
  yield* log('starting')
  return 42
})
```

| Program | Type |
| --- | --- |
| `greet` | `Program<number, Log>` |
| `greet` with a handler that prints | `Program<number, IO>` |
| `greet` with a handler that calls a server | `Program<number, Async>` |
| `greet` with a handler that does nothing | `Program<number, never>` |

An empty list means that no declared effects are left. TypeScript cannot see a
direct call to `console.log` or `fetch` inside a block, and it cannot see a
throw or an endless loop. A lint rule in version 1 rejects the direct calls we
can recognize.

## The entries

| Entry | Added by | Removed by |
| --- | --- | --- |
| `None` | an `Option` | `catchNone` |
| `Failure<E>` | a `Result`, `try`, `tryPromise` | `catchTag`, one error at a time |
| your own operation | calling it | `handle` or `handleWith` |
| `IO` | `sync`, `try` | the runner |
| `Async` | `promise`, `tryPromise` | the runner |
| `Scope<R>` | `acquireRelease`, `addFinalizer` | `scoped`, which adds `R`, the effects of the releases |

| Runner | Accepts |
| --- | --- |
| `run` | stops |
| `runSyncExit` | stops and `IO` |
| `runPromiseExit` | stops, `IO` and `Async` |

No runner accepts an open scope, so the compiler finds a resource that nobody
closes.

## What can stand in for what

A program may be used wherever more effects are allowed than it has. An
`Option` or a `Result` is already a program and needs no conversion. So helpers
that return them stay the same when the code around them starts to wait.

The other direction always takes a step. Handle an entry to remove it, run a
program to get its exit, choose an error to turn an `Option` into a `Result`,
and wrap a promise in `promise`. A program does nothing until it runs, and it
can run again. A promise has already started.

`Option`, `Result` and programs each have an instance of `Monad`. A function
written for any `Functor` or `Monad` keeps the program's list of effects.

## Which algebraic effects

A handler may do these things with a request:

- answer it once, and make its own requests to do so;
- stop the program;
- change the program's final value, with `handleWith`. Its state starts fresh
  on each run. A handler that collects a log returns the value and the lines.

In Koka's terms these are `fun`, `final ctl` and a `return` clause. A handler
cannot answer twice, because JavaScript cannot copy a running generator. It also
cannot keep a request and answer it after the handler has returned.

## How a program ends

| Exit | Cause |
| --- | --- |
| `Done(value)` | The program returned. |
| `None`, `Failure(error)` | A step stopped and nobody recovered. |
| `Cancelled(reason)` | The caller canceled the run. |
| `Defect(error)` | Something threw or rejected, and nothing caught it. |

If cleanup also went wrong, the exit is `CleanupFailed`. It has the exit above
and the cleanup errors in the order they happened.

## Rules

1. **Nothing runs after an exit except cleanup.** Cleanup runs from the inside
   out, and each cleanup finishes before the next one starts. The rule assumes
   that no plain `finally` throws during an early exit. If one does and a
   `catch` handles it, JavaScript resumes the code after the `catch`
   ([F8](findings.md)).
2. **Cleanup that makes requests goes in `ensuring`.** A plain `finally` may
   make requests when its block ends normally. During an early exit they are
   refused and reported.
3. **Cleanup cannot stop.** The compiler rejects cleanup that lists `None` or
   `Failure`. If a handler stops during cleanup, that is a cleanup error.
4. **An error is thrown at the step that asked.** This holds for `sync`, for a
   rejected promise and for a handler that throws. A `catch` around the step
   sees it, through `scoped`, `ensuring` and handlers. Stops and cancellations
   do not reach a `catch`. Use `catchTag` for a stop.
5. **Each error is reported once.** If cleanup fails while another exit is on
   its way, the error is added to the run's cleanup errors, and stays there
   even if the program recovers. If the block had succeeded, `CleanupError` is
   thrown at the end of the block, with the block's value and the errors.
6. **Recovery closes first.** `catchTag` closes the program that stopped, runs
   its cleanup and then starts the replacement.
7. **The nearest scope around a request owns the resource.** Requests made by a
   handler go to the scope around the handler, so a shared connection outlives
   the block that first asked for it. Releases run newest first. Returning a
   resource from its own scope hands over a closed one, and the compiler does
   not catch that.
8. **Cancellation waits.** The runner checks before a wait starts and after it
   ends, and never abandons one. Opening a resource is not interrupted, but the
   abort signal still reaches it. Cleanup gets a signal that is not aborted.
9. **An abort counts as cancellation** if the rejection is the abort reason, or
   an `AbortError` whose `cause` is that reason. After an abort, any other error
   ends the run as the defect. No `catch` in the program sees either one.
10. **Each operation has its own unique symbol.** The compiler rejects a wider
    key, because handling it would remove other operations from the list.

## Names in stack traces

`gen` and `fn` take a named generator function, and JavaScript puts that name in
the stack trace. We tested that on both runtimes, including after a wait. A
promise that rejects is the exception. Its trace shows only the runner. Adding
the program's path costs time on every wait, so it waits for a measurement.

## Limits we measured

- Tests cover 500 nested wrappers of any one kind. In one
  measurement on Node 26.6.0, stacked scopes failed near 900, and a warm process
  reached about 1,400 stacked handlers. A cold one failed at 1,000. Version 1
  promises 500. An explicit stack could remove the limit later.
- One million handled requests took about 1.4 seconds on Node and
  0.5 seconds on Bun, on an Apple M2 Pro with other work running. The first
  sketch took about the same.

## What version 1 leaves out

Running programs side by side, retries, schemas, tracing, list branching and
answering twice. The library has no runtime dependencies.

## What we promise and how we know

Stage 2 of the [plan](plan.md) turns these into exact statements.

| Law | Rules | Evidence planned |
| --- | --- | --- |
| After an exit, only cleanup runs. | 1, 2, 6 | Lean, and generated programs compared with TypeScript |
| Each registered release starts exactly once, newest first, inner scopes first. | 7 | the same |
| No cleanup error is lost or repeated. | 5 | the same |
| A program never receives a resource after cancellation. | 8 | Lean and controlled races |
| Handling removes one entry and adds only the handler's own. | 10 | Proved for the [current model](../research/laws/README.md); compiler tests |
| Recovery removes one failure and keeps the rest. | 6 | Lean and compiler tests |
| The monad laws hold. | | Proved for the current model; property tests |

## Changes from what Ethan approved before

- The approved answer Q5 reports a failed release alike in every scope. Here no
  runner accepts an open scope, so only `scoped` has to report it.
- The approved [acquisition statements](../research/laws/acquisition.md) put
  registration after the open. Here a slot is registered before the open and
  filled when it succeeds, which removes the race. The statements need new
  wording and approval.
- The [outcome laws](../research/laws/outcomes.md) keep `Done` when a release
  fails after success. Rule 5 throws `CleanupError` there.

## Order of the build

1. `Option` without `gen`. This is the first tarlatan task.
2. `Result` without `gen`.
3. `pipe`, type lambdas and the type classes.
4. After the proofs: programs, `Option.gen`, `Result.gen`, handlers and recovery.
5. `ensuring` and scopes.
6. The runners.
7. The lint rule for direct effects.
