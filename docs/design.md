# Cringle version 1 design

**Approved by Ethan on 2026-12-28.** This is the fifth draft with the two changes
from its [review](findings.md#2026-12-28-review-of-the-fifth-design-draft), to
rules 7 and 10. Ethan approved
more changes on the same day, in [decisions 46, 50, 57, 59, 60 and 67](decisions.md). The code in
[sketch/tracked](../sketch/tracked/README.md) follows the rules below. Its tests run on Bun and Node.

## The main idea

A program's type lists its effects. The list is an upper bound on the declared
effects: a run may meet any of them, and meets no other declared
effect if no two operations in it have the same key and the same types (rule 10). Every
supported way to stop, to reach the outside world, to wait or to hold something
open adds an entry. A handler removes an entry and adds whatever it needs
itself. A runner accepts a program only if it can perform every entry left.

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

The bound can be loose. A block with `if (false) yield* log('never')` still
lists `Log`. It covers declared effects only. TypeScript cannot see a direct
call to `console.log` or `fetch` inside a block, a throw or an endless loop. A
lint rule in version 1 finds the direct calls we can recognize. It helps a team
keep the discipline, and it cannot show that an imported function is pure.

**Code in a program is pure, except for state of its own.** This is a rule for the people who
write programs. It covers the body of a `gen`, a handler's clause and every callback.

- Anything that reads or changes something outside the run goes in `sync` or `promise`. That
  includes the clock, random numbers, logging and a shared variable.
- A program may change state that it creates during the run, if nothing outside the run can see
  the change. A handler keeps such state in `handleWith`. It may return the finished state, as a
  handler that collects a log does.
- An environment is constant and contains only plain data. Anything that acts or changes, such
  as a clock, is an operation that a handler answers.

The compiler cannot check this rule, and the types are true only for code that follows it. A
handler with the clause `() => sync(() => ++count)` adds `IO`. With `() => succeed(++count)`, the
type lists nothing, and `run` accepts the program.

**Removing an entry needs evidence.** The type may drop an effect only if the
handler covers all of it at run time.

- `handle` takes an operation whose key is one string literal.
- `catchTag` takes one string literal. A union, a wide `string`, a pattern such
  as `` `Read:${string}` `` or a number does not compile. TypeScript lets any
  number into a numeric enum member, so a number's type proves nothing.
- `catchTag` compiles only if every error in the list has a tag that is one
  string literal. A value may have fields that its type does not show, so an
  error typed `{ message: string }` could have any tag.
- `catch` recovers from every failure and gives its callback every error. Use it
  when some errors have no tag.

This assumes that a value has the type TypeScript gives it. A cast, `any` or a
number in a numeric enum can break that before Cringle sees the value.

## The entries

| Entry | Added by | Removed by |
| --- | --- | --- |
| `None` | an `Option` | `catchNone` |
| `Failure<E>` | a `Result`, `try`, `tryPromise` | `catchTag`, one error at a time, or `catch`, all of them |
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

`Async` stands for a wait and for everything the awaited function does,
including synchronous work. `IO` is for a synchronous step of its own. A
function that logs and then fetches lists `Async` alone. To see the log
separately, make it a step of its own.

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
and the cleanup errors in the order in which the library caught them.

## Rules

1. **After an exit, only cleanup runs.** When a block stops, no more of that block runs
   except its cleanup. A recovery around the block may then continue the program. When
   the whole run exits, or is canceled, nothing continues. Cleanup runs from the inside
   out, one at a time. There is one exception, which no runner can prevent. JavaScript
   resumes a generator while it closes if a plain `finally` in it leaves by `break` or
   `continue`. It also does so if the plain `finally` throws and a `catch` handles the error
   ([F8, F37, F39](findings.md)). That `catch` may be in the closing generator, or in a
   generator that called it, with no block of the library between the two. The blocks are
   `ensuring`, `scoped`, a handler and a recovery, with their clauses and replacements. `map`
   and `flatMap` are not blocks. One more case
   needs two nested `finally` blocks. An error is passing through the outer one when the
   program stops there, and the inner one leaves by a jump. The outer one then ends, and a
   `catch` can take the error ([F41](findings.md)). In every case, only the generator with
   the jump or the `catch` goes on. The lint rule in rule 2 prevents most of these cases.
2. **Cleanup that makes requests goes in `ensuring`.** In a plain `finally`, do only cleanup
   that finishes at once and does not throw. Put the rest in `ensuring` or `scoped`. A lint
   rule will forbid `yield*`, `throw` and jumps in a `finally` of a program. Without the
   rule, the result depends on how the `finally` was entered.
   - The block returned, or an exception is passing through it. JavaScript runs the `finally` as
     ordinary code, before anyone knows whether a `catch` will handle the exception. The
     `finally` may make requests. If one of them throws, that error replaces the exception. The
     exception is also lost if the `finally` leaves by `break`, `continue` or `return`, if it
     stops, as with `yield* fail(...)`, if it makes a request that no handler answers, or if the run is canceled there. JavaScript drops the
     exception before the library can see it.
   - The program is being closed, after a stop or a cancellation. Requests are
     refused and reported. An `ensuring`, a `scoped` or a recovery may run there, but the
     `finally` ends after the first one, and the exit lists an error that says so. Only a
     recovery that has nothing to recover does not end it
     ([F36](findings.md)). So put `ensuring` around the block, and not in a `finally`.

   `ensuring` may make requests in every case and loses no error.
3. **Cleanup lists no stops.** The compiler rejects cleanup whose own type lists
   `None` or `Failure`. Cleanup may still ask for an operation, and the handler
   added later may stop. The compiler cannot see that. Such a stop is a
   cleanup error at run time, and the library does not read its tag.
4. **An error is thrown at the step that asked.** This holds for `sync`, for a
   rejected promise and for a handler that throws. A `catch` around the step
   sees it, through `scoped`, `ensuring` and handlers. Stops and cancellations
   do not reach a `catch`. Use `catchTag` for a stop. Cleanup is different: a stop there is an
   error (rule 3), so a `catch` in the cleanup sees it.
5. **A cleanup error is lost only if someone catches it.** What happens to it depends on
   the block.
   - The block had succeeded. `CleanupError` is thrown at the end of the block,
     with the block's value and the errors. The caller must not go on as if a
     failed commit had worked. A `catch` that handles it settles it, and the
     run can still end as `Done`.
   - Another exit was on its way. The library adds the error to the run's cleanup errors, in the
     order in which it catches them. While an exception passes a plain `finally`, the library
     has not caught it yet, so an error that arises there may be listed before it. If the same error value is thrown more than once in a run, its place in the
     list is not promised ([F44, F57](findings.md)).
     Recovering from the other exit does not remove the error, so the run ends as
     `CleanupFailed`.
6. **Recovery comes last.** The matching stop selects the recovery. The stopped
   program closes and its cleanup finishes. Only then does the recovery's own
   code run.
7. **A scope owns what is opened in it.** `acquireRelease` takes an open that is
   one step: `sync`, `promise`, `try` or `tryPromise`. Only the library can make
   a step. A longer program, a copy of a step or an object shaped like one does
   not compile. In JavaScript, a copy opens nothing, and calling the constructor
   of a step throws.
   - Before the step, the acquisition reserves its scope. That is the nearest
     scope around the request. A request made by a handler goes to the scope
     around the handler, so a shared connection outlives the block that first
     asked for it.
   - Inside the step, as soon as the open succeeds, the scope takes over the
     release and gives it its place in the order. None of the program's code
     runs between the open and that moment.
   - When the scope ends, it runs each release once, newest first. If building
     or running a release throws, that is a cleanup error, and the others still
     run.

   To open one thing with another, acquire them in turn. The second closes
   first.

   ```ts
   const cursor = gen(function* () {
     const db = yield* acquireRelease(openDatabase, closeDatabase)
     return yield* acquireRelease(openCursor(db), closeCursor)
   })
   ```

   The library guarantees one attempt for each resource, and a report of how the attempt went. A
   broken release can leave its resource open. Returning a resource from its own scope hands
   over a closed one, and the compiler does not catch that.
8. **Once the runner sees a cancellation, the program never resumes.** Only its cleanup runs.
   Rule 1 has the one exception. If the caller cancels before the run starts, no code of the
   program runs, and the exit is `Cancelled`. The runner looks before each step, after each
   step, after the clause of a handler answers or throws, at a request that no handler answers, and when `ensuring`,
   `scoped` or a recovery ends its cleanup. These are the checkpoints. While a recovery closes its
   program, the runner does not look. It looks once the program has closed, before the replacement
   starts. JavaScript cannot
   interrupt plain code between them, so code that is already running goes on until it returns or
   reaches the next one.

   Returning is not a checkpoint. A program that cancels its own run and then
   returns has finished its work, and the exit is `Done`.

   A step that has started is never abandoned. If it was opening a resource, the
   scope owns the result, and the program does not receive it.

   There is no deadline. A step or a release that never ends keeps the caller waiting forever. A
   canceled run ends if every started step, release and cleanup ends, the program reaches a
   checkpoint, and no plain `finally` lets the program go on after it was closed (rule 1). An
   endless loop of plain code reaches no checkpoint, and neither does one that only calls
   `addFinalizer`. The same holds for a handler that nobody asks and for a `catchTag` that
   recovers nothing, since neither is a checkpoint by itself. The lint rule finds a `finally`
   that lets a program go on.
9. **An abort counts as cancellation** if the rejection is the abort reason, or
   an `AbortError` whose `cause` is that reason. After an abort, any other error
   ends the run as the defect. No `catch` in the program sees the abort or
   such an error. An error that is already on its way out when the abort arrives during
   cleanup also ends the run as the defect. If the program throws the abort reason itself,
   the exit is `Cancelled`. A cleanup error is listed beside `Cancelled`. If the program had already failed when the abort
   arrived, the exit is the failure. But if a recovery would have let
   the program go on after that failure, the exit is `Cancelled`. Cleanup gets a signal
   that is not aborted.

   A program may throw anything, and reading it can run its code. If reading a
   rejection throws, it is not an abort. If reading the tag of a failure throws,
   nobody can say whether `catchTag` handles it, so that error is thrown after
   cleanup. The same happens if the tag changes, so that `catchTag` finds no match at first and one when
   it reads the tag again: an error that says so is thrown after cleanup. Whatever goes
   wrong in the runner itself, a program that is still open gets closed.
10. **A handler answers only its own operation.** An operation has a key, which is one string
    literal, such as `"shop/Price"`. The key is its name in types and messages. Each call of
    `operation` makes a new operation, even if the key is already in use
    ([decisions 126 and 127](decisions.md)).

    ```ts
    const price = operation<string, number>()("shop/Price")
    ```

    - The nearest handler for the operation that made a request answers it. Every other handler
      passes the request outward, including one whose operation has the same key.
    - If no handler answers, the program ends as a `Defect` that names the key and says where the
      operation was declared, and the program's cleanup runs. If the run was canceled before the
      request, the exit is `Cancelled`. No `catch` sees this error, except in the library's own
      cleanup: `ensuring`, a release, or a cleanup from `addFinalizer`. There it is thrown at the
      request, and if nothing catches it, it is a cleanup error. In a plain `finally`, rule 2 applies.
    - Two operations with the same key and the same types look the same to TypeScript. A handler for
      one then removes both from the type, and the program can compile and end in that `Defect`. So
      declare an operation once, at the top of a module, and start its key with the package's name.
    - An operation's input and answer types are exact, so it cannot be widened later.
11. **Programs may nest 500 deep.** That is 500 wrappers in total around one
    step. Tests cover each kind alone and one repeating mixture of blocks,
    handlers, recovery, scopes and `ensuring`, with the default stack. They do
    not cover every mixture, and code that already uses much of the stack has
    less room.

## Names in stack traces

`gen` and `fn` take a named generator function, and JavaScript puts that name in
the stack trace. We tested that on both runtimes, including after a wait. A
promise that rejects is the exception. Its trace shows only the runner. Adding
the program's path costs time on every wait, so it waits for a measurement.

## What we measured

These are observations from 2026-12-27 on an Apple M2 Pro with Bun 1.5.0 and
Node 26.6.0. They promise nothing.

| Step | Node | Bun |
| --- | ---: | ---: |
| One step of `sync` | 0.8 us | 0.3 us |
| A scope that opens and closes one resource | 5.5 us | 1.9 us |
| `ensuring` | 0.8 us | 0.3 us |
| Recovery from a failure | 0.9 us | 0.3 us |

On Node, stacked scopes failed near 900 levels, and a cold process failed at
1,000 stacked handlers. An explicit stack could raise the limit later.

## What version 1 leaves out

Running programs side by side, retries, schemas, tracing, list branching and
answering twice. The library has no runtime dependencies.

## Stage 2: what to state and prove

| Group | Main guarantee |
| --- | --- |
| Control flow | After an exit that nobody recovers, only cleanup runs. |
| Ownership | Each successful open creates one release obligation, with the right owner and place in the order. |
| Outcomes | Cleanup errors survive recovery from another exit and stay in order. |
| Effect tracking | Handling and recovery remove only effects that they cover completely. |

The [evidence page](evidence.md) says which layers of evidence each claim needs
and which are missing.

A statement is too weak if it allows any of these. Each one broke a version of
the code.

| Case | Group |
| --- | --- |
| A caller resumes after its helper stopped (F1) | Control flow |
| A canceled program starts another step, or an outer open receives an inner resource (F13) | Control flow, ownership |
| A program runs its own code after an abort, because it was opening something (F19) | Control flow, ownership |
| A failure in the runner leaves a program open (F21) | Ownership |
| A database closes before the cursor that uses it (F12) | Ownership |
| A resource whose release cannot be built has no release at all (F14) | Ownership |
| A recovery runs before cleanup (F15) | Control flow |
| An error disappears because an abort arrives during cleanup, or came from the program itself (F18, F32) | Outcomes |
| A recovery gets an error of another type (F27) | Effect tracking |
| Two operations have one type and different keys (F33) | Effect tracking |
| A handler drops a failure or request that it does not handle (F10, F11, F23 to F26) | Effect tracking |

Ethan approved these additions on 2026-12-28. Each one happened in another library, in our
[comparison](../research/prior-art.md#cancellation-and-cleanup-without-fibers).

| Outcome | Seen in | Group |
| --- | --- | --- |
| The caller's promise settles, and then the file opens and stays open. | Effection, CAF | Ownership |
| The caller's promise settles before a close has ended. | CAF | Ownership |
| A file closes while a step that has started is still running. | Effect, Effection, CAF | Control flow, ownership |
| The body starts its next step after a cancellation. | abort-controller-x, Yieldless | Control flow |
| The error of a close replaces the error of the body, or of an earlier close. | abort-controller-x, Effection, CAF | Outcomes |
| Work fails for its own reason after a cancellation, and the exit does not contain the error. | Effect, Effection, CAF | Outcomes |

The model must treat an open as one step that also hands over ownership. If it
let other code run between the two, it would allow F13 and F19.

Lean can show that removing a covered effect is sound in the model. It cannot
show that TypeScript's types ask for the coverage. A theorem about recovery from
a list of distinct errors helps only if the types keep the errors distinct. F10,
F11, F23 to F28 and F33 all happened there, so [compiler tests](../sketch/tracked/adversarial.types.ts) and a
[search over types](../sketch/tracked/search/README.md#types) must hold that
boundary. The existing [handler proof](../research/laws/README.md) has the
same limit.

The handler model no longer matches rule 10. It assumes that two operations with the same key type are the same
operation, and since decision 126 they need not be. A request gets its answer from a handler of its own
operation. What the types promise holds only for a program in which no two operations have one key and the same types.

For the other groups, tests compare the model with the code on generated
programs. The proofs say nothing about code that calls `fetch` directly, loops
forever or keeps working after its promise settles.

## What this replaces

This design takes the place of two earlier pages.

- The [outcome laws](../research/laws/outcomes.md) keep `Done` when a release
  fails after success. Rule 5 throws `CleanupError` there, and limits O6 to
  recovery from another exit.
- The approved [acquisition statements](../research/laws/acquisition.md) register
  a release after the open succeeds, with a gap that cancellation could hit.
  Rule 7 closes the gap. Stage 2 writes the new statements.

## Order of the build

1. `Option` without `gen`. This is the first tarlatan task.
2. `Result` without `gen`.
3. `pipe`, type lambdas and the type classes.
4. After the proofs: programs, `Option.gen`, `Result.gen`, handlers and recovery.
5. `ensuring` and scopes.
6. The runners.
7. The lint rule for direct effects.
