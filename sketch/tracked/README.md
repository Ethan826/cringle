# Tracked effects

This prototype follows the numbered rules of the
[version 1 design](../../docs/design.md). It reuses `Option`, `Result`, `pipe`
and the type classes from the [first sketch](../do/README.md).

Read the files in this order.

| File | Contents |
| --- | --- |
| [signals.ts](signals.ts) | What a program can yield, with constructors and predicates |
| [program.ts](program.ts) | `Program`, `gen`, `fn` and its `Monad` instance |
| [exits.ts](exits.ts) | How a program is closed, and `ensuring` |
| [single.ts](single.ts) | The check that a key or a tag is one string literal |
| [handler.ts](handler.ts) | Operations, `handle` and `handleWith` |
| [recover.ts](recover.ts) | `catchTag` and `catchNone` |
| [effects.ts](effects.ts) | `IO`, `Async` and scopes |
| [exit.ts](exit.ts), [run.ts](run.ts) | Exits and the three runners |

[tracked.types.ts](tracked.types.ts) checks the inferred types and the mistakes
that the compiler must reject. [tracked.mjs](tracked.mjs) checks each rule at
run time. On 2026-12-27 we also broke the prototype in 22 ways, one at a time.
The tests caught each one, after five new cases. A review then found
[eight more problems](../../docs/findings.md) that the tests had missed. Three
more reviews found others.
[adversarial.mjs](adversarial.mjs) and
[adversarial.types.ts](adversarial.types.ts) keep those cases.
[closing.mjs](closing.mjs) tests what a plain `finally` does while its program closes. The
[searches](search/README.md) run every small program and check types, and
[premises.mjs](premises.mjs) tests what we assume about JavaScript.
[tags.mjs](tags.mjs) tests stops whose tag throws or changes when it is read.

## The closing protocol

Suppose a helper stops and its cleanup writes a log. The helper's generator has
to continue for the log and then end. If it ends after `next`, JavaScript
resumes the caller, which must stay closed. If it ends after `return`, the
caller closes too.

So cleanup sends a marker when it starts and when it ends. Whoever closes the
program uses `next` between the two and `return` at the end. The last marker also says
whether the block ended by itself. If it did while the program was closing, the rest of the
`finally` around it cannot run, and the exit lists an error that says so. While somebody closes
a handler, every marker from the handler except the last says that more will follow. The
markers do not appear in a program's type.
