# `Option` and `Result` with one call style, and `pipe`

This page replaces the draft `2026-12-28-option-unions.md`. Read `AGENTS.md`,
[code style](../code-style.md) and all of `src` first.

## Problem

`map`, `flatMap`, `match`, `mapError` and `fromOption` can be called in two ways today:
`map(option, change)` and `map(change)(option)`. They tell the two apart by the number
of arguments. That goes wrong when somebody passes the function by name.

```ts
const steps = [(n: number) => n + 1, (n: number) => n * 2];
steps.reduce(map, some(1)); // compiles, and gives a function, not an option
```

`reduce` calls `map` with four arguments, and `map` takes that for the second way.
Ethan decided that only the second way stays. It needs a `pipe`, and `src` has none.

The types have a second problem. This callback returns one of two options, and nobody
wrote its type down.

```ts
const label = (n: number) => (n > 9 ? some("many") : some(n));
```

TypeScript gives it the type `Option<string> | Option<number>`, a union of options.
`match`, `map`, `flatMap`, `isNone` and `isSome` refuse a value of that type.

## Task

1. **One call style.** The five functions take their callback, or the cases of `match`,
   and return a function that takes the option or the result. Remove the direct way.
2. **Unions.** Every function that takes an option or a result accepts a union of them,
   and gives the exact type.
3. **`pipe`.** Add `src/pipe.ts` with `pipe(value, ...steps)` for zero to nine steps.
4. **Checks at run time.** A subject that is neither case of its type throws a
   `TypeError` with the name of the function in its message, also for `undefined` and `null`. So
   does a callback that is not a function. `pipe` checks its steps before it runs any. It throws
   a `TypeError` if a step is not a function, or if there are more than nine.
5. **Small fixes to types.** `none<number>()` compiles. The value and error types are
   read from the fields of a value. `src/option.ts` exports the types `AnyOption` and
   `ValueOf`, and `src/result.ts` exports `AnyResult`, `ValueOf` and `ErrorOf`.
6. **Lists in errors.** `fail({ _tag: "Invalid", issues: ["negative"] })` fits the type
   `{ _tag: "Invalid"; issues: string[] }`. The literals stay exact. The fields and lists
   are no longer readonly in the type. `mapError` and `fromOption` do the same.

The coordinator's trial does all six without a cast, in 585 lines. It is in
`2026-12-28-one-call-style-spike/src`, beside this page, and its comments are placeholders. It
compiles. Of 191 ordinary programs, rewritten for one call style, 148 give what we
expect. Seven more differ only because they expect `readonly`. The draft with both
styles gave 137.

Four sets of harder type cases and a check of every wrong subject and wrong step pass too. They are
in `2026-12-28-one-call-style-spike/cases`.

## Input domain

- Values are the same as in the tasks for [`Option`](2026-12-28-option.md#input-domain)
  and [`Result`](2026-12-28-result.md#input-domain).
- Types: one option or result type, a union of them, `Option<never>`, and a type
  parameter inside one.
- Item 4 is about calls that TypeScript refuses. They come from JavaScript, or from a
  type such as `any` that hides the mistake.
- An object with the right `_tag` that somebody wrote by hand counts as an option or a
  result. The check reads only the tag.

## Rulings (settled)

Numbers in parentheses are entries in [decisions](../decisions.md).

1. Ethan (54): one call style. The direct way goes away.
2. Ethan (36, 53): unions, the exported types and `none<A>()`.
3. Ethan (57, 58): `pipe` is a function with at most nine steps. Its signatures follow
   fp-ts, whose type parameters have no default. With Effect's default of `never`,
   `pipe(1, step)` has the false type `never` if `step` is `any`.
4. Ethan (52, 57): the checks of the subject and of the callback.
5. Ethan (57, 65): lists that fit `string[]`, and no `readonly`, for `fail`, `mapError` and
   `fromOption`.
6. Ethan (56): `as any` only where nothing else works. The trial needs none, so use none.
7. Coordinator: `succeed` and `some` still widen a literal. Keeping it lost 10 of the 191
   programs.
8. Coordinator: `map`, `mapError` and `match` have two signatures, `flatMap` of `Option` has three and
   `flatMap` of `Result` has four, as in the trial. We removed each one in turn, and each time
   some program or case failed. They keep the tag of an error written in a callback, and Ethan
   asked that no program needs a new annotation for it.
9. Coordinator: making a step reads and calls nothing in it, except that it checks that
   the callback is a function. `match` does not look at its cases then, so
   `match(option, cases)` from untyped code still gives a function.
10. Coordinator: a saved step from a generic function, such as `flatMap(succeed)`, may
    give `unknown` (38). Say so in its comment.
11. Ethan (64): small modules, each importable without the rest. A call at the top level of a
    file has the comment `/* @__PURE__ */`, so that a bundler can drop it.
12. Coordinator: `TaggedError`, `traverse`, `validateAll`, the type classes and `yield*`
    are not in this task.

## Tests

Rewrite the present tests for one call style. Drop the direct half of each fact, and change
the types that expect `readonly` in an error. Change nothing else. Keep every value, count and law. The tests from
`2026-12-28-one-call-style-spike/test` have more cases for unions. They still use both call styles.

### Behavior

| Fact | Counterexample the tests must catch |
| --- | --- |
| Each of the five functions gives a function when it gets its callback, and calls nothing. | A callback that runs early |
| A second argument changes nothing: `Array.from([addOne], map)` gives steps that work. | A function that still counts its arguments |
| For each of the eight functions, a subject that is neither case throws a `TypeError` with the function's name. Try `undefined`, `null`, a function, a number, an object without a tag, one with the tag `"Other"`, a result given to `Option.map` and an option given to `Result.map`. | Each check removed, by itself. Today `Option.map` gives `none()`, and `Result.map` gives the subject back. |
| A callback that is not a function throws when the step is made, for each function but `match`. | Each check removed, by itself |
| Each callback gets the very object that is inside the option or the result, compared with `Object.is`. | A callback that gets a copy |
| `pipe` gives the same as nested calls, for zero to nine steps, and runs each step once and in order. | A step left out, one run twice, and two that changed places, at each position |
| `pipe` with an `undefined`, `null` or number step, at each position, or with ten steps, throws a `TypeError` that names `pipe`, and no step has run. | A `pipe` that stops early, ignores the tenth step, or runs the steps before the wrong one |
| An error thrown by a step of `pipe` arrives as the same object, and later steps do not run. | A `catch` in `pipe` |

### Types

| Fact | Counterexample the test must catch |
| --- | --- |
| Every function accepts a union and gives the exact type, in a pipe and as a saved step with a written input. | The present types, for each function |
| An error written inside a `flatMap` callback keeps its tag, through `fail`, `fromOption` and `mapError`, in a pipe and as a saved step. After two such errors, a `switch` over the tags compiles without a default. | A callback of type `(value) => N \| Result<B, F>` with nothing before it, which gives `string` for the tag |
| The input of a callback in a pipe is the union of the contents. | An input that widens to `unknown` |
| `isNone`, `isSome`, `isSuccess` and `isFailure` narrow a union in both branches. | A predicate that returns `boolean` |
| `pipe` infers each step from the one before it, for zero to nine steps. `pipe(1, step)` has the type `unknown` if `step` is `any`. | A default of `never` |
| `fail`, `mapError` and `fromOption` keep literals at any depth. A list in an error fits `string[]`. A class instance keeps its class. A value of type `unknown` stays `unknown`. | A `string` in place of `"Invalid"`. A readonly list. A class that loses its private fields. |
| An object with a tag of type `"Success" \| "Failure"` gives `Result<number, string>` through `map`. | The present types, which give `Result<never, never>` |
| A saved step whose callback has a written input type gives exact types, both when it is called and when it stands in a pipe. This holds for `map`, `flatMap`, `match` and `mapError`. | The last signature of each function removed, by itself. Without the case for `flatMap` of `Option`, none of the 191 programs fails. |
| A generic helper compiles with exact types. For `Q extends AnyResult`, these are `pipe(q, map(f))` with `f: (v: ValueOf<Q>) => B`, the same for `flatMap`, `mapError` and `match`, and `isSuccess(q) ? q.value : other` with the type `ValueOf<Q> \| B`. The same holds for options. | Each signature with `R extends AnyResult` removed, by itself. A predicate that narrows to `unknown`. |

These programs do not compile. Each has its exact code, its line and a corrected twin:
the direct call of each function, `steps.reduce(map, some(1))`, a result given to
`Option.map`, a plain value returned from `flatMap`, a wrong input in a pipe, and a
`pipe` with ten steps.

## Evidence

- Rule 1 of the [standard](../evidence.md) applies to the types, since they depend on the
  TypeScript compiler. The base layer is the compiler tests with their twins.
- Rules 2 and 3 apply to what the functions do. `Option` and `Result` have an exception
  (35): Lean proves the monad laws for a model, and tests alone support the rest. This
  task keeps that exception and adds nothing to it.
- `pipe` runs at most nine steps in a fixed order, and the tests cover every length and
  position. That covers the whole input, apart from what the steps themselves do.

## Rules

- No cast, no non-null assertion, no lint or compiler suppression and no `any`.
- Loosen no check. Change nothing in `sketch` or `research`.
- Every export, each overload and each type has a TSDoc comment. Cite no ruling or task
  in it. The comment on `fail` says that two error classes with the same shape become one
  inside a result, and that a `_tag` of its own on each prevents it.
- A file has at most 250 lines and a line at most 80 columns, in the format that
  `bun run format` writes.

## Commands you may run

`bun run types`, `bun run tests`, `bun run gates`, `bun run prose`, `bun run format` and
`bun run format:check`, as often as you need, exactly as written and without a pipe. Any other
command is denied. Quote the denial in the handoff, do not try to reach the same effect another way,
and go on with the rest of the work. Do not run `bun run check`. It has a search, and searches run on
GitHub. The coordinator runs the full check there on the finished tree.

## Done when

- The commands above pass in the worktree.
- Your final message is the handoff. It lists each file, and each test beside its fact.
- Write "Work incomplete" only if you stopped before the edits were finished. List open
  questions under "For the coordinator", each with what the code does now.

## For the coordinator

- Plant each counterexample in its own copy, beside a copy that passes.
- Run the 191 programs from `cringle-runs/task2/programs` on the result, with
  `src/pipe.ts` in place of the `pipe` in their `kit.ts`. Every program that passes on the trial
  must still pass.
- Bundle one file for each export, which imports only that one. Check that the bundle has
  nothing that the export does not use.
- Time `pipe` against the trial, one process for each.
- After the commit, prepare `0.1.0-alpha.1` (62).
