import assert from "node:assert/strict";
import * as A from "./async.ts";
import * as P from "./program.ts";
import * as R from "./result.ts";
import { handle, operation } from "./handler.ts";
import { pipe } from "./pipe.ts";

const watchdog = setTimeout(() => {
  throw Error("Scope stalled");
}, 5000);
const done = value => ({ _tag: "Done", value });
const cancelled = reason => ({ _tag: "Cancelled", reason });
const events = [];
const check = (...expected) => assert.deepEqual(events.splice(0), expected);
const note = line => {
  events.push(line);
};
const later = line => A.defer(() => note(line));
const stop = R.fail("stop");
const makeLog = operation();
const log = makeLog(Symbol("log"), "log");

let live = 0;
let peak = 0;
const open = A.acquire(
  async () => {
    peak = Math.max(peak, ++live);
    return {};
  },
  async () => {
    await Promise.resolve();
    live--;
  },
);
const helper = P.gen(function* () {
  return yield* open;
});
const loop = P.gen(function* () {
  for (let i = 0; i < 1000; i++) {
    yield* A.scoped(function* () {
      yield* helper;
      assert.equal(live, 1);
    });
    assert.equal(live, 0);
  }
  return peak;
});
assert.deepEqual(await A.run(loop), done(1));

// The handler goes outside both scopes. A closing log must never restart
// the code after the inner scope, even through a second handler.
const idle = makeLog(Symbol("idle"), "idle");
const pass = handle(idle, () => assert.fail("unexpected request"));
const write = handle(log, line =>
  A.wait(async signal => {
    assert.equal(signal.aborted, false);
    await Promise.resolve();
    note(line);
  }),
);
const sync = handle(log, line => P.succeed(note(line)));
const cleanup = P.gen(function* () {
  yield* log("log");
  note("after log");
});
const example = body =>
  P.gen(function* () {
    yield* later("outer");
    try {
      const result = yield* A.scoped(function* () {
        yield* later("first");
        yield* later("second");
        return yield* pipe(body, A.ensuring(cleanup));
      });
      note("continued");
      return result;
    } finally {
      note("outer finally");
    }
  });
for (const handler of [sync, write]) {
  assert.deepEqual(await pipe(example(stop), pass, handler, A.run), stop);
  check("log", "after log", "second", "first", "outer finally", "outer");
  assert.deepEqual(
    await pipe(example(P.succeed(4)), pass, handler, A.run),
    done(4),
  );
  check(
    "log",
    "after log",
    "second",
    "first",
    "continued",
    "outer finally",
    "outer",
  );
}

const controller = new AbortController();
const abort = A.acquire(
  async () => {
    controller.abort("cancel");
    return "handle";
  },
  async handle => note(handle),
);
assert.deepEqual(
  await A.run(pipe(example(abort), pass, write), controller.signal),
  cancelled("cancel"),
);
check(
  "log",
  "after log",
  "handle",
  "second",
  "first",
  "outer finally",
  "outer",
);

const problem = Error("logger");
const broken = handle(log, () =>
  A.wait(async () => {
    throw problem;
  }),
);
assert.deepEqual(await pipe(example(stop), pass, broken, A.run), {
  _tag: "CleanupFailed",
  primary: stop,
  errors: [problem],
});
check("second", "first", "outer finally", "outer");

const self = new AbortController();
const selfAbort = P.gen(function* () {
  self.abort("self");
  yield* later("deferred");
  note("continued");
});
assert.deepEqual(await A.run(selfAbort, self.signal), cancelled("self"));
check("deferred");
// A synchronous throw stays primary even if the inner release also fails.
const bodyError = Error("body");
const releaseError = Error("release");
const outerError = Error("outer");
const failRelease = cause =>
  A.defer(async () => {
    throw cause;
  });
const crash = P.gen(function* () {
  yield* failRelease(outerError);
  yield* A.scoped(function* () {
    yield* failRelease(releaseError);
    throw bodyError;
  });
  note("continued");
});
assert.deepEqual(await A.run(crash), {
  _tag: "CleanupFailed",
  primary: { _tag: "Defect", error: bodyError },
  errors: [releaseError, outerError],
});
check();

// Cancellation while the inner release waits cannot start the caller.
const closing = Promise.withResolvers();
const finish = Promise.withResolvers();
const during = new AbortController();
const delayed = P.gen(function* () {
  yield* later("outer");
  yield* A.scoped(function* () {
    yield* A.defer(async () => {
      closing.resolve();
      await finish.promise;
      note("inner");
    });
  });
  note("continued");
});
const pending = A.run(delayed, during.signal);
await closing.promise;
during.abort("during close");
check();
finish.resolve();
assert.deepEqual(await pending, cancelled("during close"));
check("inner", "outer");

// The last yield of a finalizer must keep the outer continuation closed.
const nested = A.scoped(function* () {
  yield* later("last release");
  const inner = P.gen(function* () {
    yield* example(stop);
    note("resumed");
  });
  yield* pipe(inner, A.ensuring(log("last")));
});
assert.deepEqual(await pipe(nested, write, A.run), stop);
check(
  "log",
  "after log",
  "second",
  "first",
  "outer finally",
  "last",
  "outer",
  "last release",
);
// A caught exception must not leave the caller shielded.
const caught = new AbortController();
const throwing = P.gen(function* () {
  throw problem;
});
const recover = P.gen(function* () {
  try {
    yield* pipe(P.succeed(1), A.ensuring(throwing));
  } catch (error) {
    assert.equal(error, problem);
  }
  caught.abort("caught");
  yield* A.wait(async () => note("late"));
});
assert.deepEqual(await A.run(recover, caught.signal), cancelled("caught"));
check();

// Errors during forced cleanup precede failing releases.
const failedCleanup = A.scoped(function* () {
  yield* failRelease(releaseError);
  yield* pipe(stop, A.ensuring(throwing));
});
assert.deepEqual(await A.run(failedCleanup), {
  _tag: "CleanupFailed",
  primary: stop,
  errors: [problem, releaseError],
});
// A release failure before handoff from a successful block prevents use
// of the block's value. The enclosing scope must still drain.
const failing = P.gen(function* () {
  yield* later("root");
  yield* A.scoped(function* () {
    yield* later("remaining");
    yield* failRelease(releaseError);
    return 4;
  });
  note("continued");
});
const exit = await A.run(failing);
assert.equal(exit._tag, "Defect");
assert.ok(exit.error instanceof AggregateError);
assert.deepEqual(exit.error.errors, [releaseError]);
check("remaining", "root");

// Abort during normal cleanup. Only work inside the boundary may resume.
const duringLog = new AbortController();
const blocked = Promise.withResolvers();
const logged = Promise.withResolvers();
const slow = handle(log, () =>
  A.wait(async signal => {
    blocked.resolve();
    await logged.promise;
    assert.equal(signal.aborted, false);
    note("logged");
  }),
);
const logging = A.run(pipe(example(P.succeed(4)), slow), duringLog.signal);
await blocked.promise;
duringLog.abort("logging");
check();
logged.resolve();
assert.deepEqual(await logging, cancelled("logging"));
check("logged", "after log", "second", "first", "outer finally", "outer");

// Both steps after a suspended log belong to cleanup. Only a successful
// body may reach the caller's next line. Reuse the same program twice.
const multi = P.gen(function* () {
  yield* log("started");
  yield* log("flushed");
  note("finished");
});
const protectedBody = body =>
  P.gen(function* () {
    const value = yield* pipe(body, A.ensuring(multi), A.ensuring(log("last")));
    note("caller");
    return value;
  });
const reusable = pipe(protectedBody(stop), write);
check();
for (const run of [1, 2]) {
  assert.deepEqual(await A.run(reusable), stop, String(run));
  check("started", "flushed", "finished", "last");
}
assert.deepEqual(
  await pipe(protectedBody(P.succeed(7)), write, A.run),
  done(7),
);
check("started", "flushed", "finished", "last", "caller");
assert.equal("finalizer" in A, false);

// A synchronous body failure must survive a second failure in cleanup.
const throwsBody = P.gen(function* () {
  throw bodyError;
});
const rejects = A.wait(async () => {
  throw problem;
});
for (const cleanupFailure of [throwing, rejects]) {
  assert.deepEqual(await pipe(throwsBody, A.ensuring(cleanupFailure), A.run), {
    _tag: "CleanupFailed",
    primary: { _tag: "Defect", error: bodyError },
    errors: [problem],
  });
}

const outside = P.gen(function* () {
  try {
    yield* pipe(throwsBody, A.ensuring(multi));
  } catch {
    note("caught outside");
  }
});
assert.deepEqual(await pipe(outside, write, A.run), {
  _tag: "Defect",
  error: bodyError,
});
check("started", "flushed", "finished");

clearTimeout(watchdog);
console.log("Explicit scopes, async finalizers and release order passed");
