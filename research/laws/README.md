# Widening and composition

Start with [Order.lean](Order.lean). A missing item stops before the count
matters. A failed count stops before the price request. With both inputs
present, the same order has three possible interpretations.

| Price handler | What can still happen after successful validation |
| --- | --- |
| Fixed cost | Return cost times count, with no signals |
| HTTP, forwarding every error | Request HTTP for that item and potentially fail with any error the response admits, including badCount |
| HTTP, classifying lookup errors | Request HTTP for that item and potentially fail only with unavailable |

The last two rows are exact for this model. Each theorem proves both
directions. Every listed signal is possible and no other signal is possible.
The HTTP response deliberately admits the full domain error type. Classifying
a failure changes the observable error and loses its original detail. If the
service truly cannot report badCount, a narrower answer type can express that
fact without throwing information away.

## How the proofs fit together

1. [Program.lean](Program.lean) defines well-founded trees of successes,
   absence, typed failures and requests. A request includes its arguments
   and determines the type of its answer. Sequencing replaces success
   leaves. Left identity, right identity and associativity hold for whole
   trees, including every possible answer.
2. [Widening.lean](Widening.lean) maps Option and Except (the Result model)
   into those trees. Both embeddings preserve pure, map and bind. Each is
   injective. They coincide exactly on matching successes. An explicit
   policy for converting absence to an error distributes over sequencing.
3. [Requirements.lean](Requirements.lean) distinguishes the signals a
   program can encounter (`may`) from an upper bound (`Within`). A row
   is a predicate on signals. Weakening allows a larger bound. Union is
   associative, commutative and idempotent with an empty identity.
   In `may_bind`, the second step contributes only through values the first
   can return. In `within_bind`, union is safe even when we know less.
   Answering a request preserves the bound. An empty bound leaves only
   a success because this model counts both kinds of stop as signals.
4. [Handlers.lean](Handlers.lean) replaces each request by a program that
   supplies an answer or stops. New requests escape to an outer handler.
   Forwarding leaves an operation open. Handling distributes over bind.
   A handler that forwards every reachable request preserves the tree.
   The output bound retains permitted stops and includes the signals of
   clauses for permitted requests. Removing a request is sound when no
   reachable clause can introduce it again.

A row forgets order and repetition. The tree preserves both. Two calls to
price can use one row entry and still represent two separate requests.

Earlier work covers [map coherence](Map.lean), [splitting a block](Do.lean)
and [single-shot sequencing](SingleShot.lean). The latter characterizes a
restricted form of synchronous bind. It cannot count callback executions.

## Reproduce

From the project root with the pinned Lean 4.36.0 toolchain, Node 26.6.0
and TypeScript 6.0.3 available, run

```sh
./research/laws/check.sh
tsc -p sketch/do
node sketch/do/checks.mjs
node sketch/do/widening.mjs
node sketch/do/laws.mjs
node sketch/do/price.mjs
```

The proof runner uses Lean's standard library, treats warnings as errors,
and builds in a temporary directory. The [runtime witnesses](../../sketch/do/laws.mjs)
compare finite examples of specialized and widened computations, including
callback counts and which stop wins. The [compiler checks](../../sketch/do/types.ts)
cover the inferred signal unions.

## Boundary

Lean uses pure total functions, a fixed error universe and typed requests.
It does not verify TypeScript's structural assignability, subtyping of
different error payloads, generator execution, exceptions, divergence,
cleanup, cancellation or concurrency. The TypeScript
[price handlers](../../sketch/do/price.ts) are separate code. Their
[tests](../../sketch/do/price.mjs) compare them with values worked out by
hand from these theorems, on a finite set of examples.

## Direct comparison with TypeScript

Run `bun run verify` from the root. [OrderCases.lean](OrderCases.lean)
runs the handlers in [Order.lean](Order.lean) and supplies the HTTP replies.
[compare-order.mjs](../../sketch/do/compare-order.mjs) runs the TypeScript
handlers on Bun and Node. It checks the inputs for duplicates and omissions
before accepting the results. Neither side contacts a server.

The comparison uses every combination in this table. It starts after
parsing, so an empty string and a zero count are valid inputs to the model.

| Input | Values |
| --- | --- |
| Item | Missing, empty string, `tea`, `café` |
| Count | `BadCount`, 0, 1, 3, 94906265 |
| Fixed price | 0, 1, 4, 94906265 |
| HTTP response for each of online and classified | The four prices, `BadCount`, `Unavailable` |

The two runtimes each matched Lean on 80 fixed cases and 120 for each
HTTP handler. We compared the ordered HTTP arguments and the final outcome,
including the failure payload.
Each case permits at most one HTTP request. Any residual price request
or second request is a test failure. The largest product fits within
JavaScript's safe integer range. Lean uses natural numbers. The TypeScript
count input admits only `BadCount` as an error, so the comparison excludes
Lean's additional case of an unavailable count. This finite test supplies
evidence about the implementation. It cannot establish equivalence for
every input.

Outside that range, set the fixed price and count to 94,906,267.
Lean returned 9,007,199,515,875,289. Bun and Node both returned
9,007,199,515,875,288. Both inputs are safe integers. Their product is
too large for JavaScript's `number` to represent exactly.

See [proposed Lean work](proposals.md) for the open questions about
cancellation and cleanup.
