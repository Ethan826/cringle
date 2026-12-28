# Cringle version 1 design

**Draft of 2026-12-27, awaiting Ethan's approval.** It turns the approved
[answers](plan.md#questions-the-design-must-answer) into rules. Three rules
below go further than those answers and are marked **New**.

## What version 1 contains

| Part | Contents |
| --- | --- |
| Data | `Option`, `Result`, `pipe` |
| Type classes | Effect's `TypeLambda` and `Kind`, with the instances for both data types |
| Programs | `gen`, `map`, operations and handlers |
| Cleanup | `scoped`, `ensuring`, `defer` and `acquire` |
| Runners | One that returns at once and one that returns a promise |

Running two programs side by side, schemas and list branching come later. The
library has no runtime dependencies.

## How a program ends

A program ends in one of five ways.

| Exit | Cause |
| --- | --- |
| `Done(value)` | The program returned. |
| `None` | A step was missing a value. |
| `Failure(error)` | A step failed with an error that the type lists. |
| `Cancelled(reason)` | The caller canceled the run. |
| `Defect(error)` | Something threw or a promise rejected, and nothing caught it. |

If cleanup also went wrong, the result is `CleanupFailed`, with the exit above
and a list of cleanup errors in the order they happened.

## Rules

### 1. Nothing runs after an exit except cleanup

After a stop, a cancellation or an uncaught defect, no code of the program
runs except its cleanup. Cleanup runs from the inside out. Each cleanup
finishes before the next one starts.

This rule assumes that no plain `finally` throws during an early exit. If one
does, and a `catch` around it handles the exception, JavaScript itself resumes
the caller ([F8](findings.md)). `ensuring` has no such gap.

### 2. Cleanup that makes requests goes in `ensuring`

A plain `finally` may make requests when the block ends normally. During an
early exit the request is refused and reported as a cleanup error. `ensuring`
may always make requests, including ones that wait.

The rule is the same for both runners. The synchronous runner accepts
`scoped`, `ensuring` and `defer`. It refuses at compile time any program that
still has to wait.

### 3. Cleanup has no typed failures

The compiler rejects a cleanup program whose type lists `None` or `Failure`.
Cleanup must handle its own typed failures.

### 4. A thrown error appears at the step that caused it

If a handler throws or a promise rejects, the error is thrown at the `yield*`
that asked. A `catch` around that step can handle it, whether or not the step
is inside `scoped` or `ensuring`. Stops and cancellations do not reach a
`catch`.

### 5. Each error is reported once. New

If cleanup fails while an error or a stop is already on its way out, the
cleanup error goes in the list. It stays there even if a `catch` handles the
first error, so that run cannot end as a clean `Done`.

If a release fails after its block succeeded, no other error is on its way.
The runner then throws `ReleaseFailed` at the end of the block. It has the
block's value and the release errors. The caller can catch it. Uncaught, it
becomes the defect. The whole run follows the same rule, so an inner scope and
the root report it alike.

### 6. A resource belongs to a scope

`acquire` and `defer` register with the innermost open scope. The scope
releases in reverse order when it ends. The root scope ends with the run.
Returning a resource from its scope hands over a closed resource, and the
compiler does not catch that.

**New.** Inside a handler, `acquire` registers with the scope around the
`handle` call. A shared connection then outlives the inner block that first
asked for it. A handler that wraps its work in `scoped` closes the resource
before it answers. To give the resource to the block that asked, the operation
answers with an acquisition and the block runs it:

```ts
const file = yield* yield* open(path)
```

### 7. Cancellation waits

The runner checks for cancellation before it starts a wait and after the wait
ends. It never abandons a pending wait, so an operation that ignores the abort
signal can keep the caller waiting forever. If a resource opens after the
cancellation, the runner releases it and the program never sees it.

A rejection counts as cancellation if the signal has aborted and the rejection
is the abort reason, or is an `AbortError` whose `cause` is that reason. Any
other rejection is thrown as in rule 4.

### 8. An operation is identified by its key

Each operation has its own unique symbol. The compiler rejects a wider key.
Handling an operation removes it from the type and adds what the handler asks
for.

### 9. Programs may nest 1,000 deep. New

Tests cover 1,000 nested blocks and 1,000 stacked handlers with the default
stack. In the sketch, Node 26.6.0 passed at 1,000 in each of the six cases we
tried and failed at 2,000 in two of them. Code that already uses much of the
stack has less room.

## What we promise and how we know

Stage 2 turns these into exact statements for approval.

| Law | Rule | Evidence planned |
| --- | --- | --- |
| After an exit, only cleanup runs. | 1 | Lean, and generated programs compared with TypeScript |
| Each registered release starts exactly once, inner scopes first, newest first. | 1, 6 | Lean and the same comparison |
| A program never receives a resource after cancellation. | 7 | Lean and controlled races |
| No cleanup error is lost or repeated. | 5 | Lean and the same comparison |
| Handling removes a request and adds only the handler's own. | 8 | Proved for the [current model](../research/laws/README.md); compiler tests |
| `map` and `flatMap` obey the usual laws. | | Proved for the current model; property tests |

The proofs cover a model. They say nothing about code that calls `fetch`
directly, loops forever or keeps working after its promise settles.

## Changes this makes to earlier drafts

- The [outcome laws](../research/laws/outcomes.md) keep `Done` when a release
  fails after success. Rule 5 replaces that with `ReleaseFailed`.
- The approved [acquisition statements](../research/laws/acquisition.md) need
  the revisions listed there, and rule 6 for the owner of a resource.
- The sketch does not follow rules 3, 4, 5, 6 for handlers, or 7 for
  `AbortError`. It stays as it is unless a question needs it.

## Order of the build

1. `Option` without `gen`. This is the first tarlatan task.
2. `Result` without `gen`.
3. `pipe`, type lambdas and the type classes.
4. After the proofs: programs, `Option.gen`, `Result.gen` and handlers.
5. Scopes and cleanup.
6. The runner that returns a promise.

The `gen` blocks wait because rule 1 applies to them.
