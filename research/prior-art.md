# Can Cringle earn its place in one module?

A developer should be able to import a parser, use its typed errors, and
keep the rest of the application unchanged. The harder test comes later.
If the parser needs a lookup, can the developer supply an operation and
keep its pure helpers intact? Count changes to signatures, conversions and
runtime setup. The [order example](../sketch/do/order.ts) covers the first
test. It contains one meaningful conversion, where a missing item acquires
a domain error. No dependencies or runner are required by its caller.

## The closest alternatives

| Work | What it already offers | Consequence for Cringle |
| --- | --- | --- |
| [fp-ts](https://github.com/gcanti/fp-ts), [HKT](https://github.com/gcanti/fp-ts/blob/master/src/HKT.ts), [do](https://gcanti.github.io/fp-ts/guides/do-notation.html) | Shared type classes, a URI registry and record-based sequencing. [ReaderTaskEither](https://gcanti.github.io/fp-ts/modules/ReaderTaskEither.ts.html) has conversions such as fromIO and fromTaskEither. | Keep generic functions. Test the cost of changing requirements one at a time. The project calls Effect its successor. A named successor is weaker evidence than a formal deprecation. |
| [Effect HKT](https://github.com/Effect-TS/effect/blob/main/packages/effect/src/HKT.ts), [type classes](https://github.com/Effect-TS/effect/tree/main/packages/typeclass) | Local type lambdas with slots for input, two outputs and the target. Type classes are already available separately. | Use local instances. The sketch borrows the slots and uses a simpler fallback for abstract constructors. Do not expect binary or type compatibility with Effect. |
| [Effect Option](https://github.com/Effect-TS/effect/blob/main/packages/effect/src/Option.ts) and [Result](https://github.com/Effect-TS/effect/blob/main/packages/effect/src/Result.ts) | Both have standalone gen. Running an [Effect program](https://effect.website/docs/runtime/) brings in fibers. | The closest baseline already meets the basic single-module goal. Compare cleanup and the later transition to tracked operations. |
| [neverthrow safeTry](https://github.com/supermacro/neverthrow/blob/master/src/result.ts) | A generator delegates to results and returns a final result. A failure suspends the block. | Borrow the success-through-return protocol. Cringle wraps the final plain value, so returning a Result deliberately nests it. |
| [better-result](https://github.com/dmmulroy/better-result) | Sync and async generator composition, inferred error unions and documented generator closure on early exit. | Cleanup is an existing expectation. Use this as a comparison for an async sketch. |
| [True Myth](https://github.com/true-myth/true-myth) | A library meant for local use, with Maybe and Result, plus Task for async work. | Compare the path from synchronous validation to async lookup. We have not tested whether a Task starts eagerly. |

### One observed difference

[compare.mjs](../sketch/do/compare.mjs) runs a block with a single missing
value or failure inside try/finally. On Node 26.6.0 with Effect 4.2.1,
both standalone Effect generators returned the stop value without running
finally. Both Cringle generators ran it. This probe says nothing about
Effect.gen or its scope and finalizer system. The other libraries above
were surveyed through source or documentation.

## What single-shot means here

For each step the rest of the block may run **zero or one times**.
Zero matters because an error skips it. This is an affine restriction.
[GHC's linear arrow](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/linear_types.html)
illustrates how a language can track use. [OCaml](https://ocaml.org/manual/5.3/effects.html)
checks repeated continuation use dynamically. A TypeScript function
signature permits copying and calling the function twice. See the alias
example in [types.ts](../sketch/do/types.ts). A private brand could
restrict who constructs a dictionary, but could never count its calls.

[Arnaldi's generator article](https://dev.to/effect/abusing-typescript-generators-4m5h)
explains why array branching needs replay when using a single mutable
iterator. Replay repeats ordinary code between yields, including any direct
I/O. [algebraic-effects-ts](https://github.com/3Shain/algebraic-effects-ts)
uses explicit continuations to support multiple answers. Leave branching
to ordinary flatMap in this sketch.

The [Lean model](laws/SingleShot.lean) checks a stronger, narrower rule
for these two data types. The result of bind is either fixed independently
of the callback, or equal to the callback result for one preselected value.
Option and Except satisfy it. List flatMap fails on two distinct elements.
This is an equality of results. Evaluating a pure callback twice and
discarding one result would be invisible. The driver and trace tests
address actual calls. A stateful or asynchronous single-shot system may
need a different model.

## Tracked operations

- [Koka](https://koka-lang.github.io/koka/doc/book.html) gives effects a
  place in the language's type system. In TypeScript a union of request
  records can describe the operations a cooperating program exposes.
  [Structural compatibility](https://www.typescriptlang.org/docs/handbook/type-compatibility.html)
  can conflate two unrelated requests with the same shape. Union members
  also collapse duplicates. Neither property models handler scope.
- [tinyeffect](https://github.com/Snowflyt/tinyeffect) already subtracts
  handled requests in TypeScript. Our [tests](tinyeffect/README.md) expose
  cleanup and sibling cancellation gaps. [Effection](https://frontside.com/effection/guides/v4/thinking-in-effection/)
  gives an alternative baseline for generator lifetimes and cancellation.
- [Waxwing's memo](https://github.com/Ethan826/waxwing/blob/main/research/effect-kinds/decision-memo.md)
  separates outstanding requirements, externally observable events and
  lifetime guarantees. Its [language rules](https://github.com/Ethan826/waxwing/blob/main/docs/language.md#L484)
  specify cleanup independently. A handler that supplies a price might
  make a network call. Removing Price from the outstanding operations
  cannot establish that the call never happened.

### A falsifiable precision goal

Compare a constant price handler with one that performs a tracked HTTP
request. A caller should see no remaining requests in the first case and
HTTP in the second. Give two independently defined prices the same display
name and verify that handling one leaves the other open. Try unique symbol
keys for identity, plus structural payloads. Separately ask whether
observations should survive handling. Record no stronger guarantee for
arbitrary JavaScript, which can call fetch, mutate state or throw without
declaring anything. Greater precision has to be demonstrated per example.

**Decision so far.** Generic map and local do work together. Neither alone
justifies a new library. The decisive comparison is how much changes in
one module as an external operation is added, handled, and removed again.
