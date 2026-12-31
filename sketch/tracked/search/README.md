# Exhaustive search

This is the middle layer of the [evidence standard](../../../docs/evidence.md).
It runs every program up to a size on the library and compares the result with
[oracle.mjs](oracle.mjs). The oracle evaluates the same program as plain data,
from the rules in the [design](../../../docs/design.md). It uses no generator
and imports nothing from the library.

Each comparison covers the order of all events, the exit, the cleanup errors in
order and the number of steps. [invariants.mjs](invariants.mjs) then checks each
run from its events alone:

- steps never overlap;
- once an abort is seen, only cleanup runs, and the exit does not hide the abort;
- after a stop, the body goes on only in a recovery;
- a scope that is open owns each resource, releases it once and newest first,
  does nothing else while it releases, and owes nothing when it ends;
- the clause of a handler runs only for that handler's operation, and only if no nearer handler has the same one. If
  the body asks for an operation that no handler around it has, no more of the body runs;
- if the exit lists the error of an `ensuring` body and an error from its cleanup, the body's
  error comes first.

The second and the third have one exception. If a plain `finally` throws while the program
closes, JavaScript may let a `catch` go on ([rule 1](../../../docs/design.md#rules)). So the
invariants leave out later events inside the innermost block of the library around the throw.
Only the oracle checks those.

The events record where each step ran, and which scope owns the resource that a step opened. The
code of the invariants uses neither the program, the library nor the oracle. They exist because
the library and the oracle once shared a mistake ([F19](../../../docs/findings.md)).
[invariants.test.mjs](invariants.test.mjs) breaks real runs in nineteen ways and requires a
complaint about each.

Every program runs without an abort, and with an abort at each step in four ways:
during a `sync` step, during a `promise` step, after a promise ends and before
the program sees it, and with the step rejecting because of the abort.

```sh
bun run search        # part of bun run check
bun run search:full   # part of bun run verify, about ten minutes
```

GitHub Actions also runs `search:full` on each push, in eleven parts. A last job checks that the
parts together ran as many programs as the table below says. The parts are listed in
[tools/search-parts.mjs](../../../tools/search-parts.mjs).

## Bounds

A leaf or a wrapper counts as one. What a handler does to answer is not counted.
Every program also has an outer scope and an outer handler.

| Search | Programs | Runs |
| --- | ---: | ---: |
| wide: every kind of node, up to size 5 | 395,510 | 2,670,180 |
| deep: fewer kinds of node, up to size 6 | 33,390 | 268,308 |
| closing: programs inside a plain `finally`, up to size 6 | 788,200 | 4,299,728 |
| closing on Node, up to size 5 | 63,208 | 332,408 |
| tags: stops whose tag throws or changes, up to size 6 | 100,464 | 331,868 |
| operations: two operations with one key, up to size 6 | 261,198 | 1,198,112 |
| random tags: the same kinds, sizes 6 to 15, a fixed seed | 90,000 | 343,212 |
| random: every kind of node in wide, sizes 6 to 15, a fixed seed | 90,000 | 821,720 |
| random on Node | 20,000 | 183,336 |

The random ones are samples. The others are exhaustive.

The kinds are: return, a step that works or throws, a plain `throw`, a stop, a request, plain code
that cancels the run, `acquireRelease` with a release that works, throws or cannot be built,
`seq`, a plain `finally` with and without a request, `catch`, `catchTag`, `ensuring`, `scoped`,
and a handler that takes a step, answers without one, stops or opens a resource. Three more
handlers throw: in a step, without one, or without one and just after the clause cancels the run.

The deep search uses return, a working step, a stop, a request, a working resource, `scoped`, a
handler that stops, `seq`, `catchTag` and `ensuring`.

The closing search has a plain `finally` that runs a whole program, a release without an open, a
throw of the abort reason, a handler that answers without a step, one that throws without a step,
and one whose clause throws in its own `finally`. It leaves out `acquireRelease` and code that
cancels its own run.

The operations search has requests of two operations that have the same key ([rule
10](../../../docs/design.md#rules)). Its handlers are for one or the other, and a clause takes a step or asks for the
other operation. The outer handler around every program answers only one of the two, so a request of the other
may have no answer. Its other kinds are return, a working step, a stop, plain code that cancels the run, `seq`, `catch`,
`ensuring`, and a plain `finally` that runs a program.

The tags search has a stop whose tag throws when it is read, and one whose tag throws at the
second read. Both throw the same error, so a program can throw it twice. Its other kinds are
return, a working step, a plain `throw`, a stop, `scoped`, `seq`, `ensuring`, and a plain
`finally` that runs a program. A `catch` or a `catchTag` that goes on with nothing counts as one
there.

[oracle.test.mjs](oracle.test.mjs) runs fourteen programs for rule 10 and five for rule 2. It also runs
the programs of F53 to F56, since some of those are larger than size 6. On the code before the
fix of F53, seven of the eight tests for F53 to F56 fail. The other one is no example of F55, which needs a tag that
changes.

## The monad laws

[laws.mjs](laws.mjs) checks left identity, right identity and associativity. It has 42 programs:
seven leaves, and each leaf in one of five wrappers. Associativity takes every pair of these with every
leaf, 12,348 combinations. Both sides of a law run alone, inside `ensuring` and inside `catchTag`,
without an abort and with one at each step, with `sync` and with `promise`. They have to do the
same work in the same order and end with the same exit. That is 202,776 comparisons, and none
fails. `laws.mjs twice` plants a `flatMap` that runs its callback twice, and the search rejects it.

`laws.mjs` leaves out larger programs, handlers as wrappers and `map`.

A new kind of program goes into every set, or this page says why not. The two bad tags are only
in the tags search, since each further kind makes the other sets much larger. The search missed
F46 and F47 for the same reason, in two sets: neither had a handler that only answers. The deep
set has few kinds, so that it reaches larger programs, and leaves out a handler that answers or
throws without a step.

## What it leaves out

- An abort before the run.
- A jump out of a plain `finally` ([F37](../../../docs/findings.md)).
- Errors that throw when they are read, except by their tag.
- An error value that is thrown twice, except the abort reason and the error of a tag ([F44,
  F49](../../../docs/findings.md)).
- An endless loop. [ending.mjs](../ending.mjs) has those.
- The values that steps return and handlers answer.
- More than two operations, more than one tag, `None`, `handleWith` and loops. Only the operations search has two
  operations.

Tests in [tracked.mjs](../tracked.mjs) and [adversarial.mjs](../adversarial.mjs)
cover some of these with examples.

## Types

Two more searches look for code that compiles and whose type is false. Each writes
many small functions, asks TypeScript which compile, runs those with every sample
value that TypeScript lets in, and checks the claim.

| Search | Combines | Functions | Runs |
| --- | --- | ---: | ---: |
| [recovery-types.mjs](recovery-types.mjs) | 23 error types, 8 tag types, `catchTag` and `catch` | 9,729 | 7,777 |
| [handler-types.mjs](handler-types.mjs) | 20 operation types, 20 program types, `handle` and `handleWith` | 7,200 | 816 |

For recovery, a claim says that no failure is left, that the callback gets a
certain type, or that the failure left over has a certain type. For handlers, it
says that no request is left, that the clause gets a certain input, or that the
program returns a certain type.

The lists of types and values are ours. The recovery search skips an error that is
false to its own type before the library sees it. The handler search uses programs
with one request.

## Do they find real defects?

The run search found [F18 and F32](../../../docs/findings.md), which our tests and
the reviews had missed. Run on older code, it found the wrong release order, the
lost release and the work after an abort again.

With F53 or F54 put back, one at a time, the random tags search finds each of them, in 60 and in
18 runs. The tags search up to size 6 finds neither, since their programs are larger. On the code
before the fixes, both searches also find F55.

The type searches find F23, F24, F25, F27 and F33 in the versions that had them.

On 2026-12-28 we planted six defects in the runner and three in the types. The
run search found all six, and the type search found two. The third let numbers be
tags in one of the places that refuse them, which changed nothing. With all of
those places changed, the type search and the compiler tests both find it.
