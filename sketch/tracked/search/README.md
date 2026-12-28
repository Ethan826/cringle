# Exhaustive search

This is the middle layer of the [evidence standard](../../../docs/evidence.md).
It runs every program up to a size on the library and compares the result with
[oracle.mjs](oracle.mjs). The oracle evaluates the same program as plain data,
from the rules in the [design](../../../docs/design.md). It uses no generator
and imports nothing from the library.

Each comparison covers the order of all events, the exit, the cleanup errors in
order and the number of host steps. Each program runs once without an abort and
once with an abort during each of its host steps, with `sync` steps and again
with `promise` steps.

```sh
bun run search        # about 3 seconds, part of bun run check
bun run search:full   # about 40 seconds, part of bun run verify
```

## Bounds

A leaf or a wrapper counts as one. What a handler does to answer is not
counted. Every program also has an outer scope and an outer handler.

| Grammar | Nodes | Size | Programs | Runs |
| --- | --- | ---: | ---: | ---: |
| wide | All of the kinds below | 5 | 125,214 | 474,670 |
| deep | `ret`, `io`, `stop`, `ask`, a handler that stops, `seq`, `recover`, `ensuring` | 7 | 60,460 | 250,538 |

The kinds are: return, a step that works or throws, a plain `throw`, a stop, a
request, `seq`, a plain `finally`, `catch`, `catchTag`, `ensuring`, `scoped`,
`acquireRelease` with a release that works, throws or cannot be built, and a
handler that works, throws, stops or opens a resource.

## What it leaves out

- An abort before the run or between a promise's end and its reader.
- A rejection that is itself the abort.
- A request or a throw in a plain `finally` (rule 2 and
  [F8](../../../docs/findings.md)).
- The values that steps return and handlers answer.
- More than one operation or tag, `None`, `handleWith` and loops.
- The types. The search says nothing about what compiles.

## Does it find real defects?

On 2026-12-27 it found [F18](../../../docs/findings.md), which our tests and a
review had missed. Run on the code from before that review, it found the wrong
release order, the lost release and the work after an abort again. Of ten
defects planted in the current code it found nine. Two of those needed the deep
grammar at sizes 6 and 7. The tenth was in a case listed above, and a test in
[tracked.mjs](../tracked.mjs) finds it.
