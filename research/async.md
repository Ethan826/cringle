# How far can cancellation go without fibers?

For one run or a pair of runs, Cringle can wait for cleanup without a
scheduler of its own. The [sketch](../sketch/do/async.ts) uses an ordinary
generator, a stack of releases per run and promises scheduled by the host.
It offers cooperative cancellation. If a host operation ignores abort and
never settles, the caller can wait forever.

Consider a file that opens just as the caller cancels. If we race the
open against an abort promise and forget the loser, nobody may get the
handle to close it. The sketch waits for the open, registers the close,
checks for cancellation and only then gives the handle to the program.
In the [race test](../sketch/do/async.mjs), cancellation wins. The file
closes, the write never runs, and the caller gets the cancellation result
after the close finishes. The test uses a controlled promise and a stand-in
for a file.

## What the caller writes

The [typed price example](../sketch/do/async.types.ts) keeps the order
and price handlers unchanged. The HTTP handler supplies an operation
that starts when the runner reaches it.

```ts
const get = handle(http, item => A.wait(signal => fetchPrice(item, signal)))
const pending = classified(cost({ item: 'tea', count: 3 }))
const program = get(pending)
const result = A.run(program)
```

The compiler infers `Program<number, Async | Failure<'Unavailable'>>`.
The synchronous runner refuses this program. The async runner refuses
the earlier program that still needs HTTP. After it handles `Async`, the
caller gets a promise of an exit. The exit distinguishes a successful
answer, a typed stop, cancellation, an unexpected defect and failed cleanup.
A rejected promise counts as a defect unless the signal has aborted and
the rejection is its reason. Return a Result for expected lookup errors.

## Proposed rules for this experiment

| Event | What the runner does |
| --- | --- |
| Caller already canceled | Skip the body. |
| Caller cancels during a wait | Signal the operation, await settlement and check again before resuming. A different rejection remains a defect. |
| A step returns None or Failure | Close the suspended iterator and retain the stop. |
| An acquisition succeeds | Register the release even if cancellation arrived during the wait. |
| The body ends | Await each registered release once, newest first. A later abort leaves the primary outcome alone. |
| Cleanup throws or rejects | Attempt the remaining releases. Return CleanupFailed with the primary outcome and cleanup errors in execution order. |
| A branch of `both` stops | Signal its peer before draining the stopped branch. Wait for both exits and keep them in input order. |

`acquire` and `defer` register cleanup for the whole run. An inner
generator returning does not end that lifetime. Use `acquire` for a
resource whose creation can race cancellation. A separate wait followed
by defer has a gap. The runner passes no canceled signal to a release,
though a closure can still capture one. Each release must settle for the
next one to start. A provider that rejects after partially allocating a
resource must undo that work itself.

Ordinary synchronous `finally` blocks still run. Put async releases on the
stack. A closing generator can yield from `finally`. If the runner calls
`next()` to finish that yield, an outer generator can continue after
`yield*` and execute a write. The async runner reports a yield that reaches
it during forced closure as a cleanup error and continues closing with
`return()`. A handler can consume a yield before the runner sees it.
The guarantee covers registered releases. Arbitrary yielding finalizers,
exceptions overridden inside JavaScript finally blocks and detached work
are outside it.

## Prior art

- [AbortSignal](https://developer.mozilla.org/en-US/docs/Web/API/AbortSignal#implementing_an_abortable_api)
  gives a cooperating promise API a cancellation reason. Cringle checks
  before starting a wait and after it settles. The host still controls
  when the underlying work stops.
- [AsyncDisposableStack](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/AsyncDisposableStack/disposeAsync)
  awaits disposers in reverse order and nests multiple failures in
  SuppressedError. The sketch keeps an ordered list so a caller can
  inspect a typed stop alongside every release error.
- [Trio's cancellation shields](https://trio.readthedocs.io/en/stable/reference-core.html#cancellation-and-timeouts)
  let cleanup await work despite a cancellation outside the shield.
  Cringle separates release callbacks from the body's cancellation signal.
  It has no shield for arbitrary user code or release timeout.
- [Effection](https://frontside.com/effection/guides/v4/thinking-in-effection/)
  binds child operations to their parent's lifetime. The sketch tests
  only two branches. It returns both exits after both branches settle.
  The [tinyeffect comparison](tinyeffect/README.md) found late execution
  after rejection and skipped cleanup after a typed stop.
- [Effect scopes](https://effect.website/docs/resource-management/scope/)
  separate registration from release. This experiment needs only a stack
  for each run. Lexical subscopes and unbounded task trees remain open.
- [Generator.return](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/Generator/return)
  explains why closing can yield. The [nested generator test](../sketch/do/cancellation.mjs)
  checks that an unsupported wait during closure cannot restart the caller.

## Evidence and limits

Run `bun run verify`. The async witnesses use explicit promise gates to
choose the order of events. A watchdog detects stalls. They run on Bun
1.5.0 and Node 26.6.0 with no live network calls. The implementation
depends on Web cancellation APIs, including
[AbortSignal.any](https://developer.mozilla.org/en-US/docs/Web/API/AbortSignal/any_static)
when a caller supplies a signal to a pair. The test assertions use
`node:assert/strict`. Browser behavior and real I/O adapters remain untested.

These are execution tests. The Lean model has no async or cancellation
semantics. We haven't proved fairness or bounded shutdown. Synchronous
code can run until the next checkpoint. If a host promise settles while
its provider continues work in the background, the runner cannot join
that work. A fiber scheduler alone wouldn't give the provider that ability.
