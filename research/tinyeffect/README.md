# Does Cringle need a new effects library?

Ethan decided on 2026-12-27 against changing tinyeffect. The
recommendation below is kept as the study's original conclusion.

**Try improving tinyeffect first.** Version 0.3.4 covers the generator and
typing goals well. I would use it for programs whose caller owns resource
lifetimes. I would avoid relying on it to close a file on a typed failure or
stop sibling work. Those are concrete reasons to investigate Cringle if we
want the library to own those guarantees.

## What ran

[Runtime checks](checks.mjs) record observed behavior, including the bad
outcomes. A passing check means the observation reproduced. Each open and
close is a marker inside a generator, with close in a JavaScript finally
block. No real files or network calls are involved.

| Exit | Did the generator run finally? |
| --- | --- |
| Normal return, including a second run | Yes, once per run |
| Exception thrown in the generator | Yes |
| Exception thrown by its handler | No |
| Handler calls terminate, or catch handles a typed error outside the scope | No |
| A surrounding generator catches the inner program's typed failure | Only the surrounding generator closed |
| Rejected promise via effectify, including caller-triggered AbortController rejection | No |

The [README](https://github.com/Snowflyt/tinyeffect) shows a defer example
using tap. Two callbacks ran in registration order on success. Neither ran
when a typed failure escaped past tap. In the published package, see
effected.js lines 427–444 and 2129–2135. Termination returns a done result
without closing the suspended iterator. A promise rejection rejects the
runner without throwing back into the generator.

The [Cringle sketch](../../sketch/effects.ts) closed on direct abort.
Putting a price handler between abort and the failing body lost the close.
Calling return on just the nearest iterator is insufficient.

## Parallel failure

In Effected.all, one child waited on a promise controlled by the test.
The other crossed an async boundary and failed. We waited for the parent
to settle before releasing the first child's promise, then drained the
microtasks through the next event-loop turn.

- When a promise was rejected, the order was as follows. After the parent rejected, the host work finished,
  the child executed the next statement, then it closed. That statement
  could have been a write after the caller had started recovery.
- When a typed failure was caught around all, the child was abandoned. After the parent returned the
  recovery value, the host work finished. The child neither resumed nor
  closed in the trace.
- In the success control, both results arrived and the waiting child closed.

Neither failure canceled the underlying work. Arbitrary promises have no
general stop operation. A library can offer a signal to cooperative work,
prevent late continuation, and wait for cleanup before reporting completion.
These are three separate choices. The manual AbortController test above
only cancels the host operation.

## Types, depth and cost

Construction was lazy. A second resume produced a warning and the first
answer won. [Strict TypeScript 6.0.3 checks](types.ts) accepted a handled
number program. Without the expected-error comments, an open failure named
the unhandled effect (TS2349), a string price gave a verbose overload error
(TS2769), and an attempt to resume a failure reported a missing resume
property (TS2339).

[Benchmark](bench.mjs) on Node 26.6.0, Apple M2 Pro, default stack.
Both passed every sampled recursive yield* depth through 4,000 and threw
RangeError at 5,000 and 20,000. These are sample points. Expect other limits on other machines.

| One million synchronous price requests | Median | Range |
| --- | ---: | ---: |
| tinyeffect 0.3.4 | 321 ms | 235–372 ms |
| Cringle sketch | 765 ms | 546–965 ms |

Same loop, one preinstalled constant handler, sum checked each time.
One warmup each, seven timed runs each in alternating order in one process.
[Raw measurements](timings.txt). This measures flat dispatch with no I/O.
It says little about async throughput or a real application's latency.

## What Waxwing contributes

Waxwing at b194d141 distinguishes the [research memo](https://github.com/Ethan826/waxwing/blob/main/research/effect-kinds/decision-memo.md)
from the [language rules](https://github.com/Ethan826/waxwing/blob/main/docs/language.md#L484).
The memo considers tracking deliberate crashes. The current empty row
still permits crashes and divergence. TypeScript also lets ordinary code
perform I/O behind the library's back. Describe a closed program as having
no outstanding declared requests.

Waxwing separately specifies once-only, reverse-order cleanup on normal
return, typed abort and recoverable defect. It runs remaining cleanups
after a cleanup defect and preserves the original cause. Cancellation and
continuation discard are future cases. Waxwing supplies a useful baseline
for synchronous cleanup and leaves the parallel question open.

## Decision

Start with a small upstream experiment. Test nested scopes across handlers,
a failing cleanup, and a cooperative sibling that acknowledges cancellation.
Require inner-before-outer release exactly once, preservation of the
original failure, and no late writes after parent settlement. If that
requires replacing tinyeffect's iterator and parallel execution model or
falls outside its intended scope, a focused Cringle prototype is justified.
The measurements give no reason to build it for speed or depth.

## Reproduce

From this directory with Node 26.6.0 and TypeScript 6.0.3 on PATH, run

```sh
npm ci --ignore-scripts --no-audit --no-fund
node checks.mjs
tsc --strict --noEmit --module nodenext --target es2024 types.ts
node bench.mjs
```

Expect a duplicate-resume warning and Node's experimental type-stripping
warning. The loader reads the local sketch up to its example section.
