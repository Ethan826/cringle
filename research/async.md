# How far can cancellation go without fibers?

For one run or a pair of runs, Cringle can wait for cleanup without a
scheduler of its own. The [sketch](../sketch/do/async.ts) uses an ordinary
generator, one release stack per scope and promises scheduled by the host.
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

## Explicit scopes and async finally

Each run has a root scope. `acquire` and `defer` register with the
innermost open scope. An ordinary generator helper shares its caller's
scope, so it can return a live handle. Use `A.scoped` to shorten that
lifetime. The [scope tests](../sketch/do/scopes.mjs) opened 1,000 stand-in
resources in a loop. With one scope per iteration, the peak was one live
resource on both Bun and Node.

```ts
const readOne = A.scoped(function* () {
  const file = yield* A.acquire(open, close)
  return yield* pipe(read(file), A.ensuring(log('finished')))
})
```

The caller can supply a synchronous log handler or one that waits for
I/O. In either case the log runs before the file closes. The next
iteration waits for the close. Returning the file itself from this scope
would give the caller a closed handle. TypeScript allows that mistake.

`ensuring` runs the cleanup program when the body exits. On success it
preserves the body's value. The program type includes the requests and
typed failures of both parts. Cleanup can contain several awaits and
ordinary statements after them.

```ts
const cleanup = P.gen(function* () {
  yield* log('finished')
  yield* flush()
  recordFlush()
})

const protectedRead = pipe(readFile, A.ensuring(cleanup))
```

The wrapper owns the entire `finally` block. Its private finalizer sends
the end request after `recordFlush()`, so there is no last-statement rule
for callers. The tests run two async log requests and a synchronous step
on both success and early exit. Only success reaches the caller's next
line. Nested wrappers run cleanup from the inside out. Put `ensuring`
inside `scoped` if cleanup needs the resource. Wrapping the whole scope
runs cleanup after release.

A raw async yield in a user's own `finally` still produces a cleanup
error if it reaches the runner during forced closure. Use `ensuring`
for cleanup that may suspend.

The experiment treats an exception escaping the protected body as a
defect. It reports that defect to the runner before starting cleanup,
so a second exception or rejection cannot replace the first. Catch a
recoverable exception inside the body. A surrounding JavaScript `catch`
outside `ensuring` will not see it.

A [separate recovery experiment](laws/outcomes.md) let the outer catch
receive the original exception while the runner retained cleanup errors.
That page compares Effect's `catchTag` and records the proposed Lean laws.
The sketch here still uses the earlier behavior.

### How the runner closes a scope

A plain `next()` after a yield in a closing generator can also resume
the caller of `yield*` and run a canceled write. The finalizer sends
a start and an end request. Between them the runner can advance the
generator and supply a fresh signal to waits. At the end it resumes
normal execution only if the run is still active. During forced closure
it calls `return()` again. Scope exit drains releases in reverse order
before the enclosing block continues or closes. The host schedules the
promises. Each branch needs only its iterator and local bookkeeping.

The runner accepts a submitted `defer` even if the body just canceled
itself. It skips new opens after cancellation. Use `acquire` for a resource
whose creation can race cancellation. A separate wait followed by
`defer` leaves a gap. A provider that rejects owns partial allocations.

During forced closure the runner records cleanup errors alongside the
primary outcome. If a successful inner block fails to release resources,
the experiment stops the caller with an `AggregateError` as a defect.
The inner result need not have the type of the whole program. If the
block throws and its releases also fail, the throw stays primary.
JavaScript can still replace a pending throw inside a user's own
`finally`. A captured signal can still abort a cleanup operation.
A never-settling finalizer can block the run indefinitely.

## Prior art

On 2026-12-28 we ran five libraries through the same cancellation cases. The
[survey](prior-art.md#cancellation-and-cleanup-without-fibers) has the results. What the notes
below say about other projects comes from documentation, except where they link to one of
our own tests or studies.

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
