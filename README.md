# Cringle

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/artwork/the-sailmaker-dark.png">
  <img src="docs/artwork/the-sailmaker.png" width="60%" alt="The Sailmaker: an old sailor kneels on a dock and ties a red rope to the rope ring in the corner of a sail, while a gull tugs at the other end.">
</picture>

Cringle is a small functional programming library for TypeScript. It has `Option`, `Result` and
typed effects: the type of a function shows what the function needs from outside, such as a price
from a server, and how it can fail. The library isn't finished, and there is no package to install
yet.

A cringle is the rope ring in a sail where a sailor ties a line. In the
library you attach a handler to a program in much the same way. You write the program as a
generator. It asks for what it needs, and the handler answers:

```ts
import { pipe } from './sketch/do/pipe.ts'
import { handle, operation } from './sketch/tracked/handler.ts'
import { gen, succeed } from './sketch/tracked/program.ts'
import { run } from './sketch/tracked/run.ts'

const asks = operation<string, number>()
const price = asks('shop/Price')

const total = gen(function* () {
  const each = yield* price('tea')
  return each * 3
})

const fixed = handle(price, () => succeed(4))
console.log(run(pipe(total, fixed)))
```

```text
{ _tag: "Done", value: 12 }
```

The type of `total` lists `price`. The type of `pipe(total, fixed)` does not, because `fixed` answers
every request for a price. `run(total)` does not compile, because `total` has no handler for `price`.

Failures are in the type as well. In the prototype, `yield*` also works on a `Result`. The type of
the program then lists the error, and the program stops there if the `Result` is a failure.

## What exists today

| Part | State |
| --- | --- |
| [`Option`](src/data/option.ts), [`Result`](src/data/result.ts) and [`pipe`](src/generic/pipe.ts) | In `src`, with tests. `Option` and `Result` do not work with `yield*` there yet. |
| Programs, handlers, recovery and cleanup | A [prototype](sketch/tracked/README.md) that follows the [design](docs/design.md), with one [open defect](docs/findings.md) |
| Evidence | A [search](sketch/tracked/search/README.md) looks for mistakes in the prototype. It runs hundreds of thousands of small programs and compares each run with the rules in the design. |
| Proofs | Twelve claims about the current design are proved, for a [model](research/laws/tracked/README.md) of it in Lean. One of them says that a run does what its program says. The [finished proofs](research/laws/README.md) are about an earlier version, which had no cleanup or cancellation. |

## How it differs from other libraries

You should be able to use Cringle in one module and leave the rest of the application alone. True Myth
is made for that too, and Effect's `Option` and `Result` also work alone. The differences are
elsewhere:

- [Effect](https://effect.website) is the closest relative and does far more. Effect runs every
  program on fibers and has modules for retries, for schemas and for tracing. Cringle has no fibers
  and no such modules. A Cringle program is a generator. When you run it, you get an object that
  says how the program ended, or a promise of that object. Effect's type lists the errors and the services that a program needs. Cringle's
  type lists those too. It also shows whether the program does work such as logging (`IO`) or waits
  for a promise (`Async`). If you want one library for a whole application today, use Effect.
- [fp-ts](https://github.com/gcanti/fp-ts) has a type for each combination of effects, such as
  `TaskEither` and `ReaderTaskEither`, and functions to convert between them. Cringle has one
  `Program` type with a list of effects. If you add an effect to a
  program, the list gets one more entry, and your functions without that effect stay as they are. The fp-ts README calls Effect the successor of fp-ts.
- [neverthrow](https://github.com/supermacro/neverthrow) and
  [True Myth](https://github.com/true-myth/true-myth) have results, and types for async work.
  Cringle adds requests that a handler answers. A test can answer with a fixed price, where the
  application asks a server.
- [Effection](https://github.com/thefrontside/effection.js) also builds programs from generators. It
  is made for tasks that run side by side and stop together. Cringle runs one program at a time, and
  the type of the program lists what it needs.

We ran five libraries and Cringle through the same [cancellation
cases](research/prior-art.md#cancellation-and-cleanup-without-fibers). Suppose the caller cancels
while a file is opening. Only Effect and Cringle closed the file and also kept the rest of the
program from starting. They differ when the caller cancels during other work. Cringle waits for
that work to end before it cleans up, so work that never ends keeps the caller waiting forever.
Effect cleans up at once, while the work may still be running.

## Small modules

- Each module has one job, and you can import it without the rest. `Option` and `pipe` need no other
  part of the library, and `Result` needs only `Option`.
- If you only want typed errors, you don't load any code that runs effects.
- The library has no runtime dependencies.

The first two are rules for the finished library. `src` follows them today. The prototype does not
have its final modules yet.

## Tests, searches and proofs

If a program opens a file and somebody cancels it, Cringle should close the file. Our
[standard](docs/evidence.md) for claims like that one has three layers, and a higher one never
replaces a lower one:

1. **Tests** check what we assume about JavaScript, on Node and Bun.
2. **Searches** build every program of up to five parts from a fixed set of steps and blocks, cancel
   each at every step, and compare the result with the rules. We planted six mistakes in the code
   that runs programs, and the search found all six. It once missed a real one,
   [F44](docs/findings.md), because the check had the same mistake. We corrected the check, and it
   now finds that mistake too.
3. **Proofs** in Lean cover programs of any size, on a model of the library.

The claims about how programs run have tests or searches, of the prototype or of a model of the design in
Lean. Twelve of them have a proof, for that model:

- The record of a run is one that the text of the program asks for, or the start of one
  ([proof](research/laws/tracked/CzeroProved.lean)).
- An exit closes the program from the inside out, and each cleanup starts with its first line
  and reaches its last, unless an error or an exit ends it
  ([proof](research/laws/tracked/InsideOut.lean)).
- After a stop, a cancellation or an error, no code outside cleanup runs until a recovery or a
  `catch` takes over, unless a plain `finally` makes JavaScript replace the close
  ([proof](research/laws/tracked/ClosesQuietly.lean)).
- Once the runner sees a cancellation, only cleanup runs, with the same exception for a plain
  `finally` ([proof](research/laws/tracked/LooksInTime.lean)).
- No error disappears, except in a plain `finally` or in a `catch` that takes it
  ([proof](research/laws/tracked/NoErrorIsLost.lean)).
- The record of a run makes sense: each step ends at most once and after it began, and no two
  errors share a number ([proof](research/laws/tracked/MakesSense.lean)).
- The exit says what really happened, and tells an abort from another rejection
  ([proof](research/laws/tracked/ExitIsRight.lean)).
- A canceled loop ends if its steps do, each round meets a checkpoint, all cleanup and every clause of a
  handler is finite, and no plain `finally` is outside them
  ([proof](research/laws/tracked/CanceledEnds.lean)).
- A program without an endless loop ends if its steps do
  ([proof](research/laws/tracked/FiniteEnds.lean)).
- An opened resource has an owner at once, so no cancellation can come between the open and the
  moment its owner has it ([proof](research/laws/tracked/OwnsAtOnce.lean)).
- When the owner ends, it has started each release once, the newest resource first
  ([proof](research/laws/tracked/Balance.lean)).
- The record of a run has the first cancellation, unless the run was already over, each answer that
  the runner waited for, and a failure of the runner where a step would start outside the cleanup
  of the library
  ([proof](research/laws/tracked/TellsWorld.lean)).

The [evidence page](docs/evidence.md) lists each claim with its gaps, and the
[findings](docs/findings.md) list the defects that we found, including the open ones.

## Run once, outside the loop

To work through a list, put one `gen` around the loop and call `run` once:

```ts
const totalOf = (items: readonly string[]) =>
  gen(function* () {
    let sum = 0
    for (const item of items) sum += yield* price(item)
    return sum
  })

const sum = run(pipe(totalOf(['tea', 'rope']), fixed))
```

If you build and run a program for each item instead, you pay for both every time. We
[measured the difference](research/timings.md) on the
prototype, with a loop over 25,000 short strings. It checks that each one is not empty and not too long:

| For each string | Node | Bun |
| --- | ---: | ---: |
| One `run` around the loop | about 60 ns | about 90 ns |
| One `run` for each string, of a new `gen` | about 2,100 ns | about 590 ns |
| One `run` for each string, with the generator defined once by `fn` | about 1,300 ns | about 460 ns |
| `flatMap` on `Result`, with no program | about 10 ns | about 60 ns |

A single `run` around the loop stops at the first failure. If you want a result for every item,
run each item by itself. If the work on an item needs no handler, use `flatMap` on `Result`.

## Read more

- [The vision](VISION.md) explains what we want to build and why.
- [The design](docs/design.md) has the rules for the first version. [The plan](docs/plan.md) has
  the order of work.
- [The survey](research/prior-art.md) has the details of the comparison with other libraries.
- [The first sketch](sketch/do/README.md) came before the design and the prototype. The prototype
  still uses its `pipe`.

To run the checks, install [Bun](https://bun.sh), Node 26, Python 3 and
[Lean](https://lean-lang.org), then:

```sh
bun install --frozen-lockfile
bun run verify
```

GitHub also runs the searches and the Lean checks on each push.

## License

[MIT](LICENSE)
