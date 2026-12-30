# Code style

These rules hold for `src`, and for prototypes that others may copy. The
[effect-v4 skill](../.claude/skills/effect-v4/SKILL.md) is the main source.
Cringle has no dependency on Effect, so this page says how each rule applies
here. readable-functional-code and exact-and-total also apply.

## Tagged values

Ethan asked for this on 2026-12-27.

1. One file owns each tagged type. Only that file writes the tag or reads it.
2. That file exports a constructor for each case, a predicate for each case that
   callers test, and a `match` where callers handle every case.
3. The same holds for any other field that tells cases apart, such as a key.
4. Tests use the constructors. A user's own error may be written as a literal.

`bun tools/tags.mjs` checks rule 1 for `_tag` in `src` and `sketch/tracked`.
Rule 2 has no check, so reviewers look for it. `bun tools/tsdoc.mjs` checks that `src` is documented. `bun tools/lines.mjs` checks that no
file in `src`, `test` or `tools` has more than 250 lines.

## Names

Ethan asked for this on 2026-12-27. Use the established functional programming
name where there is one, as in Haskell, PureScript and fp-ts.

| Use | Not Effect's |
| --- | --- |
| `Semigroup`, with `concat` | `Combiner`, with `combine` |
| `Monoid`, with `empty` | `Reducer`, with `initialValue` |
| `Eq`, `Ord` | `Equivalence`, `Order` |
| `Functor`, `Applicative`, `Monad`, `Foldable`, `Traversable` | Effect 4 leaves these out of its core. |

Some of these are not in version 1. The names are settled for when they come.

For anything that tradition does not name, use Effect's name if our function
behaves like Effect's. Otherwise choose a name that Effect does not have, so
that nobody expects the wrong thing.

| Cringle | Effect 4.2.1 | Notes |
| --- | --- | --- |
| `gen`, `fn`, `succeed`, `map`, `flatMap` | same | Our `fn` takes no name string and adds no tracing. |
| `sync`, `promise`, `try`, `tryPromise` | same | Ours list `IO` or `Async` in the type. |
| `catch`, `catchTag`, `ensuring`, `scoped` | same | Our cleanup errors are kept after recovery. |
| `acquireRelease`, `addFinalizer` | same | Our `acquireRelease` opens in one step, where Effect's takes any program. Our `addFinalizer` takes a program. Effect's takes a function of the exit. |
| `runSyncExit`, `runPromiseExit` | same | Both return the exit. |
| `catchNone`, `handle`, `handleWith`, `operation`, `run` | none | |

## Rules that carry over

| Rule in effect-v4 | Here |
| --- | --- |
| No throwing in core code | Return `Option`, `Result` or a program. The exception is a `TypeError` for a subject, a callback or a step that the types would refuse ([decisions 52 and 57](decisions.md)). |
| No type assertions or non-null assertions | The same. A type predicate must test what it claims. |
| Use the combinator in place of a statement | The same, with the exceptions below. |
| `async` only where a promise API is called | Only in `runPromiseExit` and in functions given to `promise`. |
| A dependency is a service behind a Layer | It is an operation, answered by a handler. |
| A test substitutes a Layer, never a global | It substitutes a handler. |
| IO and code that throws stay at the boundary | They go through `sync`, `try`, `promise` or `tryPromise`, so the type lists them. |
| Read time through `Clock` | Time and randomness are operations. |
| Combinators are curried | Each one takes its callback and returns a function that takes the data. There is no direct call ([decision 54](decisions.md)). |
| Numbers other than 0 and 1 have names | The same. |
| Each rule a machine can check has a gate | The same, with cases that must fail. |

## Exceptions

The files that drive generators may use loops, `try`, `throw` and local
mutation, because the generator protocol is made of them. Those files are the
ones for closing, handling, recovery, scopes and running. Each exception stays
inside a function that looks pure from outside.

`Schema`, `Match`, `Layer` and the collection modules have no counterpart in
version 1. The rules that depend on them do not apply.
