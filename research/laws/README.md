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
cleanup, cancellation or concurrency. The TypeScript Program runner
currently accepts only terminal signals. The price handlers are Lean
models. The next test is to implement their behavior in TypeScript and
check the same outcomes, including requests with equal display names
and different identities.
