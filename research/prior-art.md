# Can Cringle earn its place in one module?

A developer should be able to import a parser, use its typed errors, and
keep the rest of the application unchanged. The harder test comes later.
If the parser needs a lookup, can the developer supply an operation and
keep its pure helpers intact? Count changes to signatures, conversions and
runtime setup. The [order example](../sketch/do/order.ts) covers the first
test. It contains one meaningful conversion, where a missing item acquires
a domain error. No dependencies or runner are required by its caller.

## The closest alternatives

| Work | What it already offers | Consequence for Cringle |
| --- | --- | --- |
| [fp-ts](https://github.com/gcanti/fp-ts), [HKT](https://github.com/gcanti/fp-ts/blob/master/src/HKT.ts), [do](https://gcanti.github.io/fp-ts/guides/do-notation.html) | Shared type classes, a URI registry and record-based sequencing. [ReaderTaskEither](https://gcanti.github.io/fp-ts/modules/ReaderTaskEither.ts.html) has conversions such as fromIO and fromTaskEither. | Keep generic functions. Test the cost of changing requirements one at a time. The project calls Effect its successor. A named successor is weaker evidence than a formal deprecation. |
| [Effect HKT](https://github.com/Effect-TS/effect/blob/main/packages/effect/src/HKT.ts), [type classes](https://github.com/Effect-TS/effect/tree/main/packages/typeclass) | Local type lambdas with slots for input, two outputs and the target. Type classes are already available separately. | Use local instances. The [local port](../sketch/do/hkt.ts) keeps the variance rules. Cringle has its own type class key. |
| [Effect Option](https://github.com/Effect-TS/effect/blob/main/packages/effect/src/Option.ts) and [Result](https://github.com/Effect-TS/effect/blob/main/packages/effect/src/Result.ts) | Both have standalone gen. Running an [Effect program](https://effect.website/docs/runtime/) brings in fibers. | The closest baseline already meets the basic single-module goal. Compare cleanup and the later transition to tracked operations. |
| [neverthrow safeTry](https://github.com/supermacro/neverthrow/blob/master/src/result.ts) | A generator delegates to results and returns a final result. A failure suspends the block. | Borrow the success-through-return protocol. Cringle wraps the final plain value, so returning a Result deliberately nests it. |
| [better-result](https://github.com/dmmulroy/better-result) | Sync and async generator composition, inferred error unions and documented generator closure on early exit. | Cleanup is an existing expectation. Use this as a comparison for an async sketch. |
| [True Myth](https://github.com/true-myth/true-myth) | A library meant for local use, with Maybe and Result, plus Task for async work. | Compare the path from synchronous validation to async lookup. We have not tested whether a Task starts eagerly. |

### One observed difference

[compare.mjs](../sketch/do/compare.mjs) runs a block with a single missing
value or failure inside try/finally. On Node 26.6.0 with Effect 4.2.1,
both standalone Effect generators returned the stop value without running
finally. Both Cringle generators ran it. This probe says nothing about
Effect.gen or its scope and finalizer system. The other libraries above
were surveyed through source or documentation.

## What single-shot means here

For each step the rest of the block may run **zero or one times**.
Zero matters because an error skips it. This is an affine restriction.
[GHC's linear arrow](https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/linear_types.html)
illustrates how a language can track use. [OCaml](https://ocaml.org/manual/5.3/effects.html)
checks repeated continuation use dynamically. A TypeScript function
signature permits copying and calling the function twice. See the alias
example in [types.ts](../sketch/do/types.ts). A private brand could
restrict who constructs a dictionary, but could never count its calls.

[Arnaldi's generator article](https://dev.to/effect/abusing-typescript-generators-4m5h)
explains why array branching needs replay when using a single mutable
iterator. Replay repeats ordinary code between yields, including any direct
I/O. [algebraic-effects-ts](https://github.com/3Shain/algebraic-effects-ts)
uses explicit continuations to support multiple answers. Leave branching
to ordinary flatMap in this sketch.

The [Lean model](laws/SingleShot.lean) checks a stronger, narrower rule
for these two data types. The result of bind is either fixed independently
of the callback, or equal to the callback result for one preselected value.
Option and Except satisfy it. List flatMap fails on two distinct elements.
This is an equality of results. Evaluating a pure callback twice and
discarding one result would be invisible. The driver and trace tests
address actual calls. A stateful or asynchronous single-shot system may
need a different model.

## Tracked operations

- [Koka](https://koka-lang.github.io/koka/doc/book.html) gives effects a
  place in the language's type system. In TypeScript a union of request
  records can describe the operations a cooperating program exposes.
  [Structural compatibility](https://www.typescriptlang.org/docs/handbook/type-compatibility.html)
  can conflate two unrelated requests with the same shape. Union members
  also collapse duplicates. Neither property models handler scope.
- [tinyeffect](https://github.com/Snowflyt/tinyeffect) already subtracts
  handled requests in TypeScript. Our [tests](tinyeffect/README.md) expose
  cleanup and sibling cancellation gaps. [Effection](https://frontside.com/effection/guides/v4/thinking-in-effection/)
  gives an alternative baseline for generator lifetimes and cancellation.
- [Waxwing's memo](https://github.com/Ethan826/waxwing/blob/main/research/effect-kinds/decision-memo.md)
  separates outstanding requirements, externally observable events and
  lifetime guarantees. Its [language rules](https://github.com/Ethan826/waxwing/blob/main/docs/language.md#L484)
  specify cleanup independently. A handler that supplies a price might
  make a network call. Removing Price from the outstanding operations
  cannot establish that the call never happened.

## Labels for outside work

In Cringle, one entry, `IO`, covers all synchronous work outside the program. An agent looked
for systems whose types say which outside work a program does, such as reading the clock or
using the network. We checked the quotes below at their source.

| System | What it does | What happened |
| --- | --- | --- |
| [Koka](https://github.com/koka-lang/koka/blob/master/lib/std/core.kk) | `io` is an alias for labels such as `console`, `net` and `fsys`. | Still there. Reading and writing a file have the same label. |
| [Flix](https://github.com/flix/flix/pull/11739) | It had `FsRead`, `FsWrite`, `Net`, `Env`, `Exec` and `Sys`. | Removed in September 2025: "We type everything in Java world with the `IO` effect. Going forward everything else should be typed with effect handlers." |
| PureScript `Eff` | A row of labels for each kind of work | Replaced by `Effect` in 0.12. One developer called rows ["anti-modular in that you need a canonical location for an effect like DOM"](https://github.com/purescript/purescript/issues/3080#issuecomment-364639605). [Another wrote](https://github.com/purescript-deprecated/purescript-eff/issues/25#issuecomment-312741596) that the labels are strings, "and are not semantic". |
| [ZIO](https://zio.dev/guides/migrate/zio-2.x-migration-guide/) | The clock, the console and others were services in the type. | ZIO 2 took them out of the type. |
| [Effect](https://effect.website/docs/requirements-management/default-services/) | Services such as `Clock` have a default, and the type does not list them. | Outside work in `sync` is not listed either. |

Three systems took labels away from the lowest level. Flix keeps the distinction one level up,
in operations that a handler answers. Not all of the reasons apply here. In `Eff` no handler
could remove a label, and in Cringle one can. The first quote about `Eff` does apply: all code
that uses a `Clock` has to import the same one.

**What can be proved.** [ETAS](https://arxiv.org/abs/2607.17780), a preprint, has a theorem close to
the one we want: the work that a run does lies within the effects in its type (Theorem 3, with a proof
sketch). [Capturing Types](https://arxiv.org/abs/2207.03402) has a similar lemma for
capabilities. Both need a language in which a program can reach the outside only through a declared
operation. TypeScript is not one. So our statement needs a premise: each outside action goes through a
declared step, and each step does only what its label says.

**A constant environment.** [Staton](https://www.cs.ox.ac.uk/people/samuel.staton/papers/lics2013.pdf)
gives the law that reading twice gives the same answer. Koka has `effect val` for a value that a
handler supplies once.

The agent did not read a source for F*, Idris, Roc, Kyo, System C or Effekt's papers.

## What Cringle does about each

| Work | Answer |
| --- | --- |
| fp-ts, and Effect's type classes | Adopted: type classes and Effect's encoding of higher-kinded types. Rejected: one type for each combination of effects, since a list of effects avoids the conversions. |
| neverthrow, better-result, True Myth | Adopted: a generator delegates to a result, and a failure stops the block. |
| tinyeffect | Adopted: a handler removes its request from the type. Rejected as a base, since it loses cleanup. |
| Koka | Adopted: a type that lists effects, and handlers that answer once. Rejected: answering more than once, since JavaScript cannot copy a generator. |
| CAF, abort-controller-x, Yieldless, Effection, Effect's fibers | Rejected: each fails one of the cases below or needs a fiber runtime. |
| Labels for outside work, as in Koka or in Waxwing's memo | Rejected for `IO` and `Async` ([decision 81](../docs/decisions.md)). Three systems removed such labels. As in Flix, operations keep the distinction. |
| A constant environment, from Koka and Staton | Open, in the [backlog](../docs/backlog.md#purity-and-labels) |

## Cancellation and cleanup without fibers

CAF has canceled generators over promises since 2018, without fibers. On 2026-12-28 we
ran CAF, four other libraries and the [prototype](../sketch/tracked/README.md) through
the same cases, with stand-ins for files. [compare.mjs](../sketch/tracked/compare.mjs)
has one adapter for each library, which writes the same program with that library's own
feature for resources. CAF has none, so its adapter uses `finally`, as its documentation
does. In the control case, a program opens two files, writes and closes both, with no
cancellation and no error. All six passed it. Node 26.6.0 and Bun 1.5.0 printed the same
output.

| Library | How it runs a program |
| --- | --- |
| [CAF](https://github.com/getify/CAF) 15.0.1, repository from 2018 | A generator over promises. When the caller cancels, CAF calls `return` on the generator. |
| [abort-controller-x](https://github.com/deeplay-io/abort-controller-x) 0.5.0, from 2020 | Async functions that receive a signal. `spawn` has `defer` and `fork`. |
| [Yieldless](https://github.com/binbandit/yieldless) 0.2.0, from 2026 | Async functions that receive a signal, and `await using` for resources |
| [Effection](https://github.com/thefrontside/effection.js) 4.3.0 | Generators in tasks. When a task ends, it stops the tasks that it started. |
| [Effect](https://github.com/Effect-TS/effect) 4.2.1 | Generators on fibers |

### Results of the cancellation cases

The caller cancels while a file opens. The open ignores the signal and succeeds later.

| Library | Is the file closed before the caller's promise settles? | Does the body start after the cancellation? |
| --- | --- | --- |
| Cringle, Effect | Yes | No |
| abort-controller-x, Yieldless | Yes | Yes, unless the body checks the signal |
| Effection, CAF | No. The promise settles, and then the file opens and stays open. | No |

The caller cancels while the body waits for work that ignores the signal.

| Library | When does the file close? | Does the next statement of the body run? |
| --- | --- | --- |
| Cringle | After the work ends | No |
| abort-controller-x, Yieldless | After the work ends | Yes |
| Effect, Effection | At once, while the work still runs | No |
| CAF | At once, while the work still runs. The caller's promise settles before the close ends. | No |

Only Cringle waited for the work and also stopped the body. If the work never
ends, the caller of Cringle waits forever. The caller of Effect does not wait for the work,
so the work may still use the file after Effect has closed it.

### Results of the error cases

| Library | The body and a close fail | Two closes fail | Work fails for its own reason after the cancellation |
| --- | --- | --- | --- |
| Cringle | Caller gets both errors | Caller gets both | Caller gets the error |
| Yieldless | Both, in a `SuppressedError` | Both | Caller gets the error |
| Effect | Both | Both | Caller does not get it |
| abort-controller-x | The error of the close | The error of the last close | Caller gets the error |
| Effection, CAF | The error of the close | The error of the last close | Caller does not get it |

### How Cringle compares

- Like Cringle, Effect closes a file that opens after the caller cancels, and keeps the
  errors of the body and of each close. Yieldless keeps them through JavaScript's
  `await using`.
- In a short web search on 2026-12-28, with the three queries below, we found no library
  that passes all of these cases and also has a type that lists the operations that no handler has answered yet.
- [tinyeffect](tinyeffect/README.md) has such a type. Our earlier study found that it
  skips `finally` after a typed failure or a rejected promise. We left it out of this
  comparison because its published types have no signal that cancels a whole run.

We ran only the five libraries above. The searches also named others, such as
LazyPromise, tryharder and effective.ts. The three queries were:

- CAF cancelable async functions getify generators AbortController cancel token finally
  cleanup JavaScript library
- structured concurrency JavaScript library AbortSignal promises without fibers acquire
  release cancellation waits for cleanup abort-controller-x Effection
- TypeScript typed effects generator library lightweight no fiber runtime AbortSignal typed
  errors resource scope alternative to Effect

To repeat the comparison, install the versions above in an empty folder with
`npm install --ignore-scripts`, and give that folder to
`node sketch/tracked/compare.mjs`. `bun run verify` does not run the comparison, since
the libraries are not dependencies.

### A falsifiable precision goal

Compare a constant price handler with one that performs a tracked HTTP
request. A caller should see no remaining requests in the first case and
HTTP in the second. Give two independently defined prices the same display
name and verify that handling one leaves the other open. The keys are string
literals, since unique symbols failed ([F33](../docs/findings.md)). Separately ask whether
observations should survive handling. Record no stronger guarantee for
arbitrary JavaScript, which can call fetch, mutate state or throw without
declaring anything. Greater precision has to be demonstrated per example.

**Decision so far.** Generic map and local do work together. Neither alone
justifies a new library. The decisive comparison is how much changes in
one module as an external operation is added, handled, and removed again.

## How others tell operations apart

We read these sources on 2026-12-30, for [F58](../docs/findings.md) and rule 10 of the
[design](../docs/design.md).

| System | What identifies an operation or a service | Two declarations with one name |
| --- | --- | --- |
| [Effect 4](https://github.com/Effect-TS/effect/blob/main/packages/effect/src/Context.ts) | The text of its key | They share one slot. The documentation warns about it. An editor check, [deterministicKeys](https://github.com/Effect-TS/language-service/blob/main/packages/language-service/src/diagnostics/deterministicKeys.ts), can ask for keys made from the package, the path and the name. |
| [Effection](https://github.com/thefrontside/effection/blob/HEAD/lib/scope-internal.ts) | The text of its name | They share one slot. |
| [React](https://react.dev/reference/react/useContext) context | The object, compared with `===` | They are separate. A module that is loaded twice breaks the connection. |
| OCaml 5 | The declaration | They are separate. On OCaml 5.5.1, a handler for one did not catch the other, and the program ended with `Unhandled`. |
| [Protobuf for Go](https://protobuf.dev/reference/go/faq/) | An absolute name in a global registry | Depending on the version, the program panics at the start or drops the conflict. |
| [Custom elements](https://github.com/WICG/webcomponents/blob/gh-pages/proposals/Scoped-Custom-Element-Registries.md) | A tag name in a global registry | The second definition throws. The proposal for scoped registries names several versions of one library as a common cause. |

Research on effect handlers goes further than one identity for each declaration.
[Biernacki and others](https://ii.uni.wroc.pl/~ppolesiuk/papers/popl20.pdf) give each handler a fresh
label when the program runs, and compare that with exceptions in SML. The [named handlers of
Koka](https://xnning.github.io/papers/oopsla22namedh.pdf) and
[Lexa](https://cs.uwaterloo.ca/~yizhou/papers/lexa-oopsla2024.pdf) also give each handler a fresh label. The
request then goes to one chosen handler. In Cringle it goes to the nearest handler for its operation, so a fresh label for
each handler would be another design.

Cringle combines a key for the types with the identity of the declaration at run time. We found no library that
does the same, but we made only six web queries and read the sources above, so there may be one.
