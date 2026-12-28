# Generator do for one module

Read [order.ts](order.ts) first. The caller gets a synchronous
`Result<{ item: string, count: number }, 'MissingItem' | 'BadCount'>`.
The error union is inferred. The parser accepts any string that Number
converts to a positive safe integer. Validation policy is illustrative.

[core.ts](core.ts) exports the [HKT definitions](hkt.ts) and a generic
combinator called `replace`.
Define `const replaceResult = replace(R.functor)`. Then
`pipe(order, replaceResult(true))` changes only the success. A list can
participate through a local Functor dictionary. See [types.ts](types.ts)
for all three instances and the compiler's rejection cases.

The two gen functions are eager. A successful iterator returns its value
without suspending. A missing value or failure yields itself. The shared
[driver](stop.ts) calls next once on the outer generator. If it receives
a stop it closes the iterator and returns that stop. Synchronous finally
blocks run from the inside out. A thrown cleanup error escapes. A second
stop during cleanup causes an exception after trying to close enclosing
blocks. No async cleanup or aggregation of errors is provided.

The type constraint applies to the yielded value. It cannot identify the
origin of a compatible structural value, prevent caller-written iterators
from leaking, or prove an arbitrary function uses a callback at most once.
Use these iterators with yield* inside gen. Resuming a stop manually throws.
[Prior art and design limits](../../research/prior-art.md) cover the alternatives.

From this directory with Node 26.6.0 and TypeScript 6.0.3 run

```sh
tsc -p .
node checks.mjs
node widening.mjs
node laws.mjs
node price.mjs
```

The compiler checks exact inferred types and expected errors.
The runtime tests compare both generators with flatMap, check exit order
and exercise 100,000 sequential successes. For the optional comparison,
`node compare.mjs ../../../hodos` uses an existing local Effect installation
in the sibling Hodos project. The sketch itself has no package dependencies.

## Widening into a program

The two data types already satisfy the iterator interface in
[Program](program.ts). You can pass an Option to Program.map without converting it.
[The mixed example](widening.ts) combines Option and Result directly.
A yield delegates to a step, while returning the value keeps it as data.
The inferred signal union distinguishes None from Failure<'BadCount'>.
Use Result.fromOption when absence should have a domain-specific meaning.

This borrows [Effect v3's structural subtyping](https://github.com/Effect-TS/effect/blob/main/migration/yieldable.md)
with a different absence policy. The common interface covers sequencing.
There is no automatic interpretation of arbitrary values in callbacks.
Program.gen defers its body. Calculating its arguments may already have done
work. Structural typing alone cannot guarantee a fresh iterator on every run.

## Handlers

[handler.ts](handler.ts) defines operations and answers them.
[price.ts](price.ts) adds a price lookup to the order, with the three
handlers from the [vision](../../VISION.md). The order code in
[order.ts](order.ts) and [widening.ts](widening.ts) did not change.

For an order that passed validation, [the inferred types](price.types.ts)
match the signal kinds and error labels in the [Lean model](../../research/laws/Order.lean).
Lean also specifies the exact item in the HTTP request. TypeScript infers
`string` for the item, so we check the actual argument at runtime.

`LookupError` means `'BadCount' | 'Unavailable'`.

| Handler | Signals from `cost` after handling price | What happens if HTTP replies with BadCount |
| --- | --- | --- |
| `fixed` | `never` | The handler uses the fixed price directly |
| `online` | `Http` or `Failure<LookupError>` | The caller gets BadCount |
| `classified` | `Http` or `Failure<'Unavailable'>` | The caller gets Unavailable |

The full `total` program also admits `None` and `Failure<'BadCount'>` from
validation. Even with a known successful input, TypeScript uses the
declared parameter types. A bad count stops the order before the lookup,
so `classified` leaves that error alone. See the [direct comparison](../../research/laws/README.md#direct-comparison-with-typescript)
for the test inputs and numeric limits.

A unique symbol identifies each operation, so two operations may share a
display name. The compiler rejects a key of type `symbol` or a union of
keys. Removing such a key from the type would remove other operations too.

[price.mjs](price.mjs) checks results, requests and cleanup. A stopped
program closes its blocks from the inside out, with other handlers in
between. A request in a plain `finally` works on a normal exit. After a stop
the handler refuses it, and `P.run` throws. See findings
[F1 and F8](../../docs/findings.md). If a clause throws, the blocks close and
the exception escapes. The block that made the request cannot catch it.

On 2026-12-27, with Node 26.6.0 on an Apple M2 Pro and the default stack:

- One million price requests through one handler took about 920 ms.
- A request inside 3,000 nested blocks worked, and 5,000 overflowed.
- A request through 1,000 stacked handlers worked, and 2,000 overflowed.

On the same machine, Bun 1.5.0 took about 360 ms for the million requests and
passed both depth tests at 5,000, the deepest we tried.

The handlers above are synchronous. The [async runner](async.ts) can
interpret a wait that a handler requests. See the [cancellation study](../../research/async.md)
for the proposed release rules and the tests on Bun and Node.

## Type class laws

[The compiler checks](hkt.types.ts) exercise the four slots. For an
abstract constructor, the input is contravariant, both outputs are
covariant and the target is invariant. Concrete constructors use their
own definitions. For example, applying a function in a Result to an
argument in a Result preserves both possible error types.

Run `bun run witnesses` to exercise the [shared law suite](properties.mjs)
on Bun and Node. Each runtime checks ten properties for each instance,
with 100 trials per property. fast-check generates integers, strings and
functions, including functions that return a stop. A separate example
checks which failure wins when both operands fail. Keep the seed and
path from a failure to replay it.

See the [upstream notices](THIRD_PARTY_NOTICES.txt) for the sources of
the HKT definitions, instances and tests.
