# Findings

Reviews of the sketch, newest first. Each finding stays here until a commit
fixes it or Ethan decides against a fix.

## 2026-12-27, review of commit 1326302

Observed on Bun 1.5.0 and Node 26.6.0, with the same results on both.

### F1. A stopped program can keep running. Fixed.

A handler now refuses a request made in a plain `finally` during early exit
and reports an error. [closing.mjs](../sketch/do/closing.mjs) checks it on
both runtimes. This is what the review observed before the fix:

A helper stops, and its plain `finally` makes a request. If a handler answers
that request without waiting, the code after the helper runs.

```ts
const helper = P.gen(function* () {
  try {
    yield* R.fail('stop')
  } finally {
    yield* log('closing')
  }
})
const caller = P.gen(function* () {
  yield* helper
  write() // runs, although the helper stopped
})
```

The result is still `Failure('stop')`, so the caller of the program cannot see
that the write happened. `P.run` and `A.run` both do this, and so does a
canceled run.

The cause is the closing loop in `sketch/do/handler.ts`. It calls `next()`
after it answers a request made during closure. JavaScript then treats the
`yield*` in the caller as finished and resumes the caller. `A.ensuring` avoids
this with an end marker. The tests in `sketch/do/price.mjs` missed it because
no code followed the helper.

### F2 to F6. Exits that need a decision

| ID | Observed | Question |
| --- | --- | --- |
| F2 | An outer `catch` sees a throw through `scoped` unless a release also fails. It never sees one through `ensuring`, even if cleanup succeeds. It never sees a rejected wait. | When may a program catch a defect? |
| F3 | If a release fails after success, the root scope returns `CleanupFailed` with the value. An inner scope returns a defect without the value. | Should both report the same thing? |
| F4 | A typed failure in cleanup becomes the primary result after success, and a cleanup error after a stop. | May cleanup have typed failures? |
| F5 | A resource that a handler acquires closes with the scope that made the request. A shared connection can close too early. | Who chooses the scope? |
| F6 | `timers/promises`, `events.once` and `fs.readFile` reject with an `AbortError` whose cause is the reason. The runner reports a defect. | Does that count as cancellation? The [S5 revision](../research/laws/acquisition.md#review-before-proof) says yes and awaits approval. |

### F7. The outcome laws cannot detect F1

O1 through O6 say how results combine. F1 returns the right result and runs
the wrong code. We need a law about the order of events: after a stop, a
defect or a cancellation, no code of the body runs except its cleanup.

### F8. A plain `finally` that throws can restart its caller. Limit of JavaScript.

A helper stops and its plain `finally` throws. If a `catch` in the caller
handles that exception, the code after the `catch` runs. JavaScript resumes
the caller itself, so no runner can prevent it. The run still returns the
stop and does not mention the exception. Cleanup in `A.ensuring` does not have
this problem.

### F9. `pipe` ignores extra steps in JavaScript

The sketch's `pipe` takes at most three steps. The compiler rejects a fourth.
In a `.mjs` file nothing does, and the extra step is dropped without an error.
This hid a missing handler in a test. The `pipe` in `src` must refuse or
support any number of steps.

### F2 to F6 in the prototype

[sketch/tracked](../sketch/tracked/README.md) settles F2 to F6 as the
[design](design.md) proposes. The first sketch still behaves as described above.
