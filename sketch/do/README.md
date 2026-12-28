# Generator do for one module

Read [order.ts](order.ts) first. The caller gets a synchronous
`Result<{ item: string, count: number }, 'MissingItem' | 'BadCount'>`.
The error union is inferred. The parser accepts any string that Number
converts to a positive safe integer. Validation policy is illustrative.

[core.ts](core.ts) supplies the type lambda and one generic combinator.
`replace(R.functor)(true)(order)` changes only the success. A list can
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

The Request case is a type probe only. The runner accepts terminal signals
and rejects outstanding requests at compile time. No request handler or
async interpreter is implemented here.
