# Cringle guarantees

**This page describes the first sketch.** For the current design, see
[evidence](evidence.md).

## Evidence at a glance

| Area | Lean | TypeScript |
| --- | --- | --- |
| Synchronous composition and effect handlers | [Synchronous models and proofs](../research/laws/README.md) | Separate compiler and runtime tests |
| Price handlers | Model and generated examples | [320 comparisons per runtime](../research/laws/README.md#direct-comparison-with-typescript) on Bun and Node |
| Acquisition and cancellation | Original statements approved, revisions pending | Controlled races in the [async study](../research/async.md) |
| Explicit scopes and `ensuring` | No model yet | [Scope tests](../sketch/do/scopes.mjs) on both runtimes |
| Recovery with cleanup errors | Proposed laws only | Isolated exception probes. No Cringle `catchTag` yet. |

The price comparisons cover a finite set of synchronous examples.
They provide no evidence about cancellation or cleanup.

## Proposed guarantee for recovery

**Draft awaiting approval.** Suppose a read and a close both fail.
Returning a cached value should leave the close failure visible.
The [outcome proposal](../research/laws/outcomes.md) lists the six laws,
the assumptions and the difference between the prototype and the current
runner. The current runner bypasses the outer catch on a body throw.

## Cancellation during acquisition

**Approved on 2026-12-27. Lean proof pending.** See [decision 10](decisions.md)
and the [six statements and their assumptions](../research/laws/acquisition.md).

**Scope under review.** The model stops at successful handoff. It says
nothing about release after normal completion. The approved wording also
leaves gaps on early exit. See the [proposed revisions](../research/laws/acquisition.md#review-before-proof).

Suppose you cancel while a file opens. Cringle waits for the open to
settle, even if the provider ignores cancellation. Otherwise the caller
could get a cancellation result just before the file opens. Nobody
would be there to close it.

If the file opens, the runner registers its release before checking
whether to give the handle to your program. If cancellation is pending
at that check, your program never receives the handle. The runner calls
each registered release once, newest first, and waits for each to finish
or fail before moving on. You get the first cancellation reason and any
cleanup errors in the order they occurred. A failed close can leave the
file open.

If the open rejects, the provider owns any partial allocation. A rejection
that matches the active abort reason counts as cancellation. A different
error remains a defect. Cancellation after handoff cannot take the handle
back.

**There is no deadline.** An open or release that never settles can keep
the run pending forever. Eventual completion also requires iterator
closure to finish and the host to schedule the runner.

The [TypeScript experiment](../research/async.md) tests particular races.
The planned Lean proof covers a model of one acquisition and its cleanup.
We have yet to compare that model with the runner.
