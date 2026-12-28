# Recovering a failure when cleanup also fails

**Superseded in part.** The [third design draft](../../docs/design.md#what-this-replaces)
changes these statements. If Ethan approves it, stage 2 rewrites them.

**Draft for review, 2026-12-27.** O1 through O6 are unresolved. Ethan
has not approved them. Lean proofs have not started. There are no axioms
to report yet. [Decision 10](../../docs/decisions.md) covers the original
acquisition statements only.

## The case to settle

A read throws. Closing the file also fails. The enclosing `catch` recognizes
the read exception and returns a cached value. Did the run succeed?

We propose letting the caller recover the read while keeping the close
failure visible. The catch receives the exact value thrown by the body.
The run returns the following exit.

```ts
{
  _tag: 'CleanupFailed',
  primary: { _tag: 'Done', value: cached },
  errors: [closeError],
}
```

If the catch rethrows the original exception, the primary becomes
`Defect(readError)` and the same cleanup error remains. If the caller
recovers, the proposed exit contains the recovery result. It does not
also keep a history of handled exceptions. The catch has already seen
the original. Retaining that history would require a separate decision.

## Proposed definitions

All definitions below are proposals. Start with one completed computation.
The input includes the cleanup outcomes in observed execution order.

- `D1` A primary outcome is `Done(value)`, `None`, `Failure(error)`,
  `Cancelled(reason)` or `Defect(exception)`. A typed failure may have a
  tag. A defect with a `_tag` field is still a defect.
- `D2` An outcome is a pair `(p, xs)` of a primary and a finite list
  of cleanup errors. Publish `p` when the list is empty. Otherwise publish
  `CleanupFailed(p, xs)`. Only a published `Done` is a clean success.
- `D3` A cleanup attempt reports success or one error. Define
  `record` to keep the pair on success and append one error on failure.
  Define `finish(o, attempts)` by applying `record` from left to right.
  Give attempts distinct IDs in test traces. Two attempts can report
  the same error value.
- `D4` A recovery rule selects a primary and supplies a replacement
  outcome. On a miss, `recover` returns the input. On a hit, replace
  the primary and append the recovery's cleanup errors after the old
  list. Model a handler's completed result as data. It may itself fail.
- `D5` `catchTag(t, h)` selects only `Failure(e)` where the tag of
  `e` equals `t`. The abstract exception rule selects only a body
  exception and gives its original value to the handler. Native catch
  runs before the runner publishes a defect. This rule models the result
  of that catch. It does not give callers a way to catch all defects.

## Statements for approval

Each claim quantifies over all well-typed inputs to these definitions.
Each has status **unresolved, proof not started**.

| ID | Claim | Check that would expose a mistake |
| --- | --- | --- |
| O1 | Any finite sequence of successful cleanups leaves the entire outcome unchanged. | Start with a cancellation and an earlier cleanup error. |
| O2 | Recording a failed cleanup with error `e` on `(p, xs)` gives `(p, xs ++ [e])` for every primary. | A failed close after success must retain the successful value. |
| O3 | Finishing inner attempts then outer attempts equals finishing their concatenation. The final list is exactly the old list followed by every failed attempt's error in execution order. | Use two identical errors with a success between them, then a distinct outer error. |
| O4 | When recovery selects `p` and yields `(q, ys)`, the result for `(p, xs)` is `(q, xs ++ ys)`. A miss leaves the entire pair unchanged. | Recover a read error with a fallback whose own close fails. Keep both close errors in order. |
| O5 | A matching typed failure gives `catchTag` the original payload and O4's replacement. All other primaries remain unchanged. | Try the same tag on a defect, a cancellation reason and a cleanup error. Also try a different typed failure. |
| O6 | If `xs` is nonempty, any finite sequence of recording cleanup and recovering primaries preserves `xs` as a prefix. Publishing the result always yields `CleanupFailed`. | Recover twice. Let the second handler return `Done`. A bare success would refute the claim. |

O1, O2, O4 and O5 mostly check that the definitions match the proposed
policy. O3 and O6 say what happens under composition. For O3 and O6
reuse Lean's `List.append_nil` and `List.append_assoc` from
`Init/Data/List/Basic.lean` in the pinned Lean 4.36.0 toolchain.

**Order matters.** Suppose recovery itself records a cleanup error.
Moving recovery across another cleanup can reverse two errors. We propose
preserving each execution's order. We do not propose a general law that
`catchTag` commutes with `ensuring`.

## What the model assumes

Inputs are finite. Tags have decidable equality. Represent exception
identity with opaque tokens. A separate runtime check uses `Object.is`.
Assume one observation per completed cleanup attempt. O3 says how to
combine the observations. Proving that the runner actually initiates
each required release exactly once belongs in the scope model.

This model starts after classification. We still need to decide how a
typed stop inside cleanup becomes a cleanup error, what an inner scope
reports if its body succeeds but release fails, and when an exception
from a handler clause should enter the suspended generator. We also need
to decide whether a caller may continue using a recovered value while a
cleanup error remains pending. O6 governs publication at the end of a run.

The model says nothing about scheduling, termination, native generator
control flow, error identity in a JavaScript engine or TypeScript's
inference. It cannot rescue an exception already overwritten in a user's
own `finally` block.

## Prior art and observations

[Java try-with-resources](https://docs.oracle.com/javase/tutorial/essential/exceptions/tryResourceClose.html)
keeps the body exception primary and attaches close failures as suppressed
exceptions. [JavaScript resource disposal](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/SuppressedError)
throws a wrapper with the new disposal error and the earlier suppressed
error. [Python finally](https://docs.python.org/3/reference/compound_stmts.html#finally-clause)
makes the earlier exception the context of the new one. Cringle's
proposal keeps a separate list so it can handle frozen objects and
primitive throws without changing the thrown value.

### Effect 4.2.1

[Effect's expected errors](https://effect.website/docs/v4/error-management/expected-errors)
explain typed recovery. We checked the installed 4.2.1 implementation
of `catchTag`, `findRecoverableError` and `ensuring` in
`src/internal/effect.ts`. The following results are observations on Bun
1.5.0 and Node 26.6.0. They concern that version. The probe used a
separate installation and added no Cringle dependency.

Let `body` fail with `{ _tag: 'Read' }` and let `close` succeed, fail
with `{ _tag: 'Close' }` or die with that value. Compare the three
expressions with `Effect.runSyncExit`. Inspect every failure reason.

```ts
const recover = Effect.catchTag('Read', () => Effect.succeed('cached'))
const protectedRead = Effect.ensuring(body, close)
const outside = recover(protectedRead)
const inside = Effect.ensuring(recover(body), close)
```

| Close | Before recovery | Outside | Inside |
| --- | --- | --- | --- |
| Success | Fail Read | Success cached | Success cached |
| Typed failure | Fail Read, Fail Close | Success cached | Fail Close |
| Defect | Die Read, Die Close | Die Read, Die Close | Die Close |

With two typed failures, the outer handler recovered the first and the
result contained no trace of Close. A defect prevented typed recovery.
Repeating all three cases with a body that died with the Read tag never
invoked typed recovery. This is why O5 separates selection by tag from
O6's rule about keeping cleanup errors visible.

### Cringle's current sketch and the isolated prototype

The [current runner](../../sketch/do/async.ts) reports a body throw to
the driver before cleanup. The [scope tests](../../sketch/do/scopes.mjs)
expect the outer catch to be bypassed. `catchTag` is a proposal.
The [async study](../async.md) describes the sketch's current behavior.

A temporary copy tested a different protocol. Let the body exception
propagate through a generator's `finally`. Report a second failure
separately to the driver, then let JavaScript rethrow the original.
For a rejected cleanup wait, deliver the rejection back at the suspended
wait. For a failing handler clause, try `iterator.throw(error)` at the
suspended request. This last change affects other handlers too.

On each runtime, 24 cases combined three thrown values (a frozen Error,
a string and `undefined`), two catch actions (return 42 or rethrow),
two cleanup failures (throw or reject) and two handler arrangements
(direct or through an unrelated handler). Each checked the caught value
with `Object.is`, the primary outcome and the single cleanup error's
identity. Two more cases used a cleanup request whose handler threw or
rejected. The rejection initially lost the body exception. Routing the
clause failure back to the request made both cases pass.

These were one-off probes. The prototype deliberately failed the current
test that expects the outer catch to be bypassed. It has no checked-in
implementation or continuous test coverage. The probes did not cover
cancellation during recovery or prove the protocol safe for all handlers.

## Proposed verification order

1. Review D1 through D5 and O1 through O6. Resolve the classification questions before
   claiming that TypeScript implements the model.
2. After approval, prove the outcome laws and check their axioms. Compare
   generated examples with a TypeScript implementation on Bun and Node.
   Include equal errors, nested recovery and a handler that fails.
3. Extend the [acquisition proposal](acquisition.md#review-before-proof)
   with scope exit after normal handoff. Specify the observed sequence of
   attempts separately from the function that combines their results.
   Compare traces against the runner before claiming agreement.
