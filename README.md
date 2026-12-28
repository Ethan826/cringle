# Cringle

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/artwork/the-sailmaker-dark.png">
  <img src="docs/artwork/the-sailmaker.png" width="60%" alt="The Sailmaker: an old sailor kneels on a dock and ties a red rope to the rope ring in the corner of a sail, while a gull tugs at the other end.">
</picture>

Cringle is an experiment toward a small functional programming library for
TypeScript, with `Option`, `Result` and typed effects. You write each program
as a generator. There is no package to install yet.

A cringle is the rope ring in a sail where a sailor ties a line. Here, a program
asks for what it needs, and you attach a handler that answers:

```ts
import { pipe } from './pipe.ts'
import * as P from './program.ts'
import { fixed, price } from './price.ts'

const total = P.gen(function* () {
  const each = yield* price('tea')
  return each * 3
})

const answered = pipe(total, fixed(4))
console.log(P.run(answered))
```

```text
{ _tag: "Done", value: 12 }
```

TypeScript lists `price` in the type of `total` and removes it from the type of
`answered`. If you call `P.run(total)`, it does not compile.

In `pipe(total, fixed(4))`, the handler supplies a price of 4 for every
item. The [sketch](sketch/do/README.md) also has an
[async runner](research/async.md) for handlers that wait for a promise.

## Read more

- [The vision](VISION.md) explains what we want to build and why.
- [The design](docs/design.md) of version 1 is approved. We have not built it yet.
- [The prototype](sketch/tracked/README.md) follows the design, except for one
  [open defect](docs/findings.md) in cleanup.
- [The sketch](sketch/do/README.md) has the code, its tests and its limits.
- [The guarantee catalog](docs/guarantees.md) starts with cancellation during acquisition.
- [The Lean proofs](research/laws/README.md) check the laws on a model.
- [The survey](research/prior-art.md) compares Cringle with fp-ts, Effect and
  other libraries.

To run the checks, install [Bun](https://bun.sh), Node 26, Python 3 and
[Lean](https://lean-lang.org), then:

```sh
bun install --frozen-lockfile
bun run verify
```

## License

[MIT](LICENSE)
