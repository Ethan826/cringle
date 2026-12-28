# Cringle vision

You should be able to use Cringle in one TypeScript module and leave the
rest of the application alone. Start with an order parser. Return a
`Result` to the caller. When you later need a price from a server, the
functions that validate the order should stay exactly as they were.

Cringle takes its starting point from fp-ts, with Effect-style higher-kinded
types and generator-based `do` notation. We want a library small enough to
read, with typed effects that you can use without a fiber runtime.
We're still testing the design. There's no public API or package to install.

## Start with ordinary values

At the edge of the module, turn a missing JavaScript value into `None`.
Inside, use `Option` when a value may be absent and `Result` when you know
what went wrong. The distinction matters. A missing item name might mean
the user hasn't finished an order. A bad count is a validation error.

Here's the [working example](sketch/do/widening.ts). The parser has already
checked the two fields. We want to combine them without choosing an error
for the missing name.

```ts
import * as O from './option.ts'
import * as R from './result.ts'
import * as P from './program.ts'

export const order = (
  name: O.Option<string>,
  quantity: R.Result<number, 'BadCount'>,
) =>
  P.gen(function* () {
    const item = yield* name
    const count = yield* quantity
    return { item, count }
  })
```

TypeScript [infers](sketch/do/types.ts) the success type of each step
and both ways the block can stop.

```ts
Program<{ item: string; count: number }, None | Failure<'BadCount'>>
```

If the name is missing, the block stops before it reads the quantity.
If the caller decides that a missing name means `MissingItem`,
[`Result.fromOption`](sketch/do/order.ts) is where to say so.

## Widening without wrappers

`Option` and `Result` already have the iterator that [`Program`](sketch/do/program.ts)
requires. TypeScript calls this structural typing. You can pass either
value directly to `Program.map` or use it in `Program.gen`. We call that
widening. The value stays the same.

The programmer chooses when to interpret a value. In a program,
`return name` returns the whole option as a successful result.
`return yield* name` returns the string or stops with `None`.
The smaller `Option.gen` and `Result.gen` blocks run immediately.
`Program.gen` defers its body until you run it.

This is the convenience we want to keep from
[Effect 3](https://github.com/Effect-TS/effect/blob/main/migration/yieldable.md).
Effect already offers standalone data types and generators. The question
for Cringle is how much code you have to change when a local computation
starts doing I/O. In fp-ts you might move from `IO` to `TaskEither` and
then to `ReaderTaskEither`. Each move can mean a new set of combinators.
We'd like to keep the same helpers and let TypeScript infer each new requirement.

## Which operations can we share?

The [type class sketch](sketch/do/core.ts) uses Effect's `TypeLambda` and
`Kind` approach. You can write a function once in terms of `map` and use
it with `Option`, `Result` or a list. You can define the list instance in
your own module. The sketch uses four type parameters. Compatibility
with Effect remains open.

Generator blocks have a stricter limit. After a step, the rest of the
block may run once or never. A list's `flatMap` can run it once per
element. JavaScript can't copy a running generator, and replaying the
block could repeat a write. The [driver](sketch/do/stop.ts) keeps the
iterator private. TypeScript can restrict what a block yields, but it
can't count how often someone calls a callback.

## What does a handler change?

A sailor attaches a line to a rope eye called a cringle. Here you attach
a handler to a program. The program asks for a price. The caller chooses
how to answer.

In `Program<A, S>`, `S` lists the signals the caller may see. A stop ends
the computation. A request such as `Price` needs an answer before the
computation can continue. A handler can make requests of its own.

The [Lean order model](research/laws/Order.lean) shows why subtracting
`Price` from a union isn't enough. Suppose both fields passed validation.
What can the caller still see?

| How the handler supplies the price | Possible signals after handling |
| --- | --- |
| Use a fixed price | No signals. The program returns the total. |
| Ask HTTP and pass through every error its response type allows | `HTTP`, `Failure<BadCount>` or `Failure<Unavailable>` |
| Ask HTTP and report every lookup failure as unavailable | `HTTP` or `Failure<Unavailable>` |

Why can `BadCount` come back? In this model the HTTP response admits every
domain error. Converting them all to `Unavailable` loses detail. If the
service can only report lookup errors, we can give its response a narrower
type and keep the detail.

We want to track declared operations as precisely as TypeScript allows.
A union gives an upper bound. It forgets order and repetition, and an
early stop can make a later request unreachable. Koka shows how to track requests in a type. Waxwing asks
what an empty set of requests promises. In TypeScript, even a program with no declared signals can call `fetch` directly, throw or
loop forever. Cleanup needs a separate guarantee.

## What we know so far

The [Lean proofs](research/laws/README.md) show that widening preserves
`pure`, `map` and `flatMap` in the model. The two embeddings agree exactly
on successes with the same value. The proofs also tell us when a handler
eliminates a request and which signals it can introduce.

We check TypeScript separately. The [runtime tests](sketch/do/laws.mjs)
compare results and count callback calls. The [current runner](sketch/do/program.ts)
can return a success, absence or failure. TypeScript rejects a call to that
runner if the program still needs an answer. The [earlier experiment](sketch/effects.ts)
can answer requests, but an intervening handler can prevent `finally`
from running. Run `bun run verify` to check the generator sketch and Lean proofs.

Cringle will have its own interpreter. The [prior art survey](research/prior-art.md)
and [tinyeffect study](research/tinyeffect/README.md) show what existing
libraries do and where they lose cleanup. We can also use what we learn
from Hodos's small, pipe-friendly `Option` and `Result`.

## The next experiment

Add the three price handlers to the TypeScript order example. Compare
the inferred types and the execution traces with the Lean model. Count
which helpers and caller signatures had to change. Give two operations
the same display name and check that handling one leaves the other open.

Before settling on a design, test cleanup across nested handlers and
decide how to handle cancellation and deep programs. The
[backlog](docs/backlog.md) records the failures we've seen so far.
