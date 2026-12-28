# Cancellation during acquisition

Ethan approved S1 through S6 and their assumptions on 2026-12-27.
See [decision 10](../../docs/decisions.md) and the
[guarantee catalog](../../docs/guarantees.md). Lean proofs are pending.

## Promise to the caller

If you cancel while a resource is opening, the runner waits for the
outcome. If the open succeeds and cancellation wins, the runner withholds
the resource from the body. Before the run settles, the runner calls the
matching release exactly once and waits for it to finish or fail. If it
fails, the caller can see both the cancellation and the cleanup error.

## Model

Model one [run](../../sketch/do/async.ts) at a single call to acquire.
Allow an arbitrary finite stack of older registrations with fresh IDs.
Give the new acquisition ID i, independent of the value it returns.
Record these events separately.

- The caller requests cancellation. The first reason sticks.
- The runner starts the acquisition. The provider fulfills with a resource
  or rejects with an error. Allow arbitrary delay before the runner reacts.
- On fulfillment the runner registers the release. The runner checks
  cancellation and either selects cancellation or resumes the body with
  the resource. The successful check and handoff form one synchronous step.
- The runner closes the iterator on early exit. It starts and finishes
  releases one at a time. Finishing includes a throw or rejection.
  Settlement publishes the primary outcome and any cleanup errors.

Allow cancellation between fulfillment and registration, and between
registration and the check. The latter overstates the scheduling freedom
of ordinary JavaScript. Abstract synchronous iterator closure as returning
a finite list of errors. Stop modeling normal body execution at handoff.
Model the entire cleanup path when cancellation wins.

## Statements

Quantify over all traces from the initial state. S1 through S5 concern
finite prefixes, including prefixes of runs that never settle.

| ID | Claim | Case that distinguishes it |
| --- | --- | --- |
| S1 | If already canceled at entry, the runner never starts i. On rejection it neither hands off i nor registers or releases i. | A rejected open may still require cleanup of an older registration. |
| S2 | On fulfillment, registration of i precedes either decision. If cancellation is pending at the check, the runner selects cancellation and never hands off i. Otherwise it hands off i exactly once at that step. | Fulfill, cancel, then let the runner process the fulfillment. Also check the uncanceled path to rule out a runner that always refuses delivery. |
| S3 | No prefix contains two starts of release for the same ID. Each release must use the resource and function registered for its ID. | Two distinct acquisitions can return the same value. Repeated aborts must not duplicate either release. |
| S4 | After starting i the runner cannot settle before processing its outcome. If cancellation wins after fulfillment and the run settles, the release starts equal the reverse registration sequence, including i. Each start has a matching finish before the next start or settlement. | A runner that starts close and immediately returns fails even if close later succeeds. |
| S5 | On the canceled path the primary outcome retains the first cancellation reason. Cleanup errors appear in execution order. A rejection during open counts as cancellation only if it matches the active abort reason under `Object.is`. Otherwise the primary outcome is a defect. | A failing close must leave cancellation visible. A separate I/O rejection racing with abort must remain visible too. |
| S6 | If cancellation is pending before handoff, the runner eventually settles under the progress assumptions below. | Let the open ignore abort forever. Safety still holds, but eventual settlement fails. |

For S6, include the pre-canceled case and cancellation during a pending
open or before the decision. An unrelated rejection may lead to settlement
with a defect. No theorem requires cancellation to undo a completed handoff.

## Assumptions

| Scope | Restriction and consequence |
| --- | --- |
| Provider | One invocation has at most one outcome. Successful fulfillment transfers one release obligation. On rejection the provider owns partial allocations. |
| Runner | One driver controls the iterator. The signal is sticky. No reentrant code can run between the final check and handoff through the built-in request protocol. Internal bookkeeping succeeds. |
| Resource | The release function may fail. To infer actual closure, assume the release succeeds and closes the right resource. Exclude independent use or closure by outside actors. |
| Cleanup | The runner owns a finite stack. Cleanup cannot restart the body or add unbounded work. Arbitrary yielding finalizers and detached work are outside this model. |
| Progress for S6 only | Every pending acquisition and invoked release eventually settles. Iterator closure terminates. The host eventually schedules every continuously enabled runner step. No time bound follows. |

## Proof and implementation checks

Track ownership from fulfilled but unregistered, to registered, to releasing,
to finished. Handoff grants access while the scope retains the obligation.
Prove by induction over transitions that no obligation disappears or
duplicates. Derive the order and settlement claims from that invariant.
For S6 use progress of each pending step and induction on the remaining
stack. A separate counterexample should let a runner forget a pending
open on abort, then allow the provider to fulfill after settlement.

[Kotlin's resource handoff discussion](https://kotlinlang.org/api/kotlinx.coroutines/kotlinx-coroutines-core/kotlinx.coroutines/suspend-cancellable-coroutine.html#returning-resources-from-a-suspended-coroutine)
describes a similar race. See also the [async study](../async.md).
The [acquisition test](../../sketch/do/async.mjs) controls fulfillment and
release independently. The [cancellation tests](../../sketch/do/cancellation.mjs)
exercise additional races. These tests supply examples only. Compare
generated Lean traces with the TypeScript runner once the model exists.
