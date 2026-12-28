# Exhaustive search

This is the middle layer of the [evidence standard](../../../docs/evidence.md).
It runs every program up to a size on the library and compares the result with
[oracle.mjs](oracle.mjs). The oracle evaluates the same program as plain data,
from the rules in the [design](../../../docs/design.md). It uses no generator
and imports nothing from the library.

Each comparison covers the order of all events, the exit, the cleanup errors in
order and the number of steps. [invariants.mjs](invariants.mjs) then checks each
run from its events alone:

- after an abort, nothing runs but cleanup, and the exit does not hide the abort;
- each resource that opened has exactly one release attempt;
- no step starts before the last one has ended.

The invariants use neither the library nor the oracle. They exist because the
library and the oracle once shared a mistake ([F19](../../../docs/findings.md)).

Every program runs without an abort, and with an abort at each step in four ways:
during a `sync` step, during a `promise` step, after a promise ends and before
the program sees it, and with the step rejecting because of the abort.

```sh
bun run search        # part of bun run check
bun run search:full   # part of bun run verify, a minute or two
```

## Bounds

A leaf or a wrapper counts as one. What a handler does to answer is not counted.
Every program also has an outer scope and an outer handler.

| Search | Programs | Runs |
| --- | ---: | ---: |
| wide: every kind of node, up to size 5 | 150,921 | 1,224,138 |
| deep: fewer kinds of node, up to size 6 | 33,390 | 268,308 |
| random: every kind, sizes 6 to 15, a fixed seed | 90,000 | 986,004 |
| random on Node | 20,000 | 219,452 |

Only the first two are exhaustive. The random one is a sample.

The kinds are: return, a step that works or throws, a plain `throw`, a stop, a
request, `acquireRelease` with a release that works, throws or cannot be built,
`seq`, a plain `finally` with and without a request, `catch`, `catchTag`,
`ensuring`, `scoped`, and a handler that works, throws, stops or opens a
resource. The deep search uses return, a working step, a stop, a request, a
working resource, `scoped`, a handler that stops, `seq`, `catchTag` and
`ensuring`.

## What it leaves out

- An abort before the run, or from the program's own plain code.
- A throw in a plain `finally` ([F8](../../../docs/findings.md)).
- Errors that throw when they are read.
- The values that steps return and handlers answer.
- More than one operation or tag, `None`, `handleWith` and loops.
- The types. The search says nothing about what compiles.

Tests in [tracked.mjs](../tracked.mjs) and [adversarial.mjs](../adversarial.mjs)
cover some of these with examples.

## Does it find real defects?

It found [F18](../../../docs/findings.md), which our tests and a review had
missed. Run on older code, it found the wrong release order, the lost release and
the work after an abort again. On 2026-12-27 we planted eleven defects in the
current code, and it found ten. The eleventh was in the first case listed above,
and tests find it.
