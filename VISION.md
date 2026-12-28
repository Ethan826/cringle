# Cringle vision

Cringle aims to be a small functional programming library for TypeScript
in the spirit of fp-ts, with Effect-style higher-kinded types and
generator-based `do` notation.

The adoption test is one module. A developer can use Cringle to write
a parser, return its result to ordinary TypeScript, and leave the rest of
the application alone. Later the parser needs an external lookup. How
many helpers must change? Keep conversions for decisions like choosing
an error for a missing value. Avoid requiring a new family of combinators
each time a program gains a dependency, a failure or an async step.

Start with a concrete question. Can someone write a function once using
`map`, use it with both `Option` and `Result`, and add a new instance in
their own module? Follow Effect's `TypeLambda` and `Kind` approach so the
caller can describe a type constructor locally. The [first sketch](sketch/do/README.md)
uses four slots. Compatibility with Effect remains an open question.

A generator should let the caller write a sequence of dependent steps.
For `Option`, the first missing value ends the block. For `Result`, the first
failure ends it and preserves the error. Each `yield*` should infer the
success type. The same notation should work for programs with typed effects.

## Typed effects

A program says what it needs, such as a price or a line in a log, and the
caller decides who answers. The type lists the remaining declared requests.

A cringle is a rope eye at the edge of a sail, where you attach a line. In this
library you attach a handler.

Status on 2026-12-27. The sketches, comparison and Lean models are
research. No public API has been chosen.

## An example

This program runs in [the sketch](sketch/effects.ts):

```ts
const total = (item: string, count: number) =>
  gen(function* () {
    if (count < 1) return yield* fail({ code: "BadCount" });
    const each = yield* price(item);
    yield* log(`${item} costs ${each}`);
    return each * count;
  });
```

Its type lists three operations: `fail`, `price` and `log`. A handler answers one
or more of them, and the type then lists only the rest. `run` compiles only when
none are left. So a test can answer `price` with a fixed number, and the real
program can ask a server.

## What it should have

- Making a tracked effects program does nothing. It starts when you run it, and you can run it
  again. Plain Option and Result blocks run immediately.
- Programs are written with generators. `yield*` gives the value of a step with its
  type, so a program reads from top to bottom.
- Operations and handlers work like the algebraic effects of Koka. To report a
  failure, a program performs an operation whose handler does not continue it.
- `Option` and `Result` are included, with functions that work in a pipe.
- There is no runtime with fibers. The library should stay small enough to read.

## What the original effects sketch showed

The sketch has 44 lines and was run on Node 26.6.0. It has no async operations and
no cleanup, and it uses `any` inside.

- TypeScript infers the operations of a program, and removes those that a handler
  answers. It refuses to run a program with an open operation, and it refuses a
  handler that gives a value of the wrong type.
- A handler can continue a program only once, because JavaScript cannot copy a
  generator that has started. A search that goes back and tries another answer
  does not fit.
- 1,000 nested programs worked, and 5,000 overflowed the stack.
- 1,000,000 operations took about one second. That is fine beside a network call
  and too slow for the inner loop of a parser.

## Questions to answer before a design

1. **Which instances support generator-based do?** A live JavaScript
   generator advances once per step. A lawful monad can invoke its
   continuation more than once, as array flatMap does. Decide
   whether other instances need the same protocol. The [do sketch](sketch/do/README.md)
   restricts which values can suspend the block and keeps control of the
   iterator inside the driver.
2. **How do async operations work without fibers?** One answer is that only the
   last step, the runner, knows about promises.
3. **What happens to an open file when a program stops early?** Decide when
   cleanup runs after a failure, and after a cancellation.
4. **What does the library promise?** A type that lists no operations says nothing
   about exceptions or endless loops. The research on effects in Waxwing asks the
   same question about its word `pure`.
5. **Which laws hold?** For example, a handler for an operation that a program
   never uses should change nothing. Test each law.

## Proofs and tests

Use Lean where a proof helps settle a design question or establishes a
law for all inputs. [Map.lean](research/laws/Map.lean) checks that mapping
through flatMap and pure agrees with map under Lean's lawful monad
assumptions. [Do.lean](research/laws/Do.lean) proves that splitting a finite
block into two preserves its result under those assumptions. It also
checks short-circuit results for Option and Except, a model of Result.

[SingleShot.lean](research/laws/SingleShot.lean) shows why the synchronous
stop-or-return model fits Option and Except and excludes list branching.

The [widening and composition proofs](research/laws/README.md) cover
typed requests, the two embeddings, signal bounds, and handler laws.
Run the Lean suite with `./research/laws/check.sh`.
These proofs cover the models. Check TypeScript inference with compiler
tests and compare each implementation against the laws. Use execution
traces to check callback counts, generator cleanup and cancellation.

## Prior art

The [survey](research/prior-art.md) compares local adoption, sequencing,
cleanup, and tracked operations. Effect already offers standalone data
types and generators. The question is how far we can take typed effects
without requiring a fiber runtime.

| Work | What to learn from it |
| --- | --- |
| [fp-ts](https://github.com/gcanti/fp-ts) | Data types, type classes and generic combinators |
| [Koka](https://koka-lang.github.io/koka/doc/book.html) | Handlers that continue, handlers that stop, and effects in types |
| [Effect Handlers, Evidently](https://www.microsoft.com/en-us/research/publication/effect-handlers-evidently) | Why handlers that only answer can be fast |
| [Effect](https://github.com/Effect-TS/effect) | Generators, typed failures and services in TypeScript, and what its runtime adds |
| [algebraic-effects-ts](https://github.com/3Shain/algebraic-effects-ts), [effkit](https://www.npmjs.com/package/effkit), [algebraify](https://www.npmjs.com/package/algebraify) | Other answers in TypeScript and JavaScript |
| Waxwing, in its folder `research/effect-kinds` | Which promises an effect type can make |

## Its place beside Hodos

Hodos has its own small `Option`, `Result` and `pipe`, with tests that compare them
with those of Effect. Cringle can start from that code. Hodos has no dependencies
and does not need Cringle.

## What the comparison settled

The [tinyeffect study](research/tinyeffect/README.md) concerns the effects
part of Cringle. Its cleanup and cancellation gaps deserve investigation.
We can decide whether to reuse its runner independently of the case for
a functional programming library.

## Next step

The [Lean order model](research/laws/Order.lean) shows how a handler can
introduce new requests and errors. Extend the TypeScript [order example](sketch/do/order.ts) with a price lookup. Keep
validation pure. Compare a constant handler and a handler that requests
HTTP. Check that the second exposes HTTP after price is handled, and
that two operations sharing a display name can be handled independently.
Measure what changes in the calling module and in the inferred types.
