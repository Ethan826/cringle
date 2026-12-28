import assert from "node:assert/strict";
import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import * as A from "./async.ts";
import * as R from "./result.ts";
import { handle } from "./handler.ts";
import { online, cost, http } from "./price.ts";

const watchdog = setTimeout(() => {
  throw Error("Cancellation stalled");
}, 5000);
const fail = R.fail("bad");
const crash = Error("crash");
const rejection = A.wait(async () => {
  throw crash;
});
const cancellation = reason => ({ _tag: "Cancelled", reason });

// Abort inside the body after run's entry check, before acquire starts.
{
  const controller = new AbortController();
  const events = [];
  const body = P.gen(function* () {
    yield* A.defer(() => {
      events.push("older release");
    });
    try {
      controller.abort("before open");
      yield* A.acquire(
        async () => {
          events.push("open");
        },
        () => {
          events.push("new release");
        },
      );
    } finally {
      events.push("finally");
    }
  });
  assert.deepEqual(
    await A.run(body, controller.signal),
    cancellation("before open"),
  );
  assert.deepEqual(events, ["finally", "older release"]);
}

// Equivalent to the tinyeffect sibling probes. Keep the failing scope
// open to check that cancellation reaches its sibling before cleanup ends.
for (const [body, primary] of [
  [fail, fail],
  [rejection, { _tag: "Defect", error: crash }],
]) {
  const events = [];
  const waiting = Promise.withResolvers();
  const aborted = Promise.withResolvers();
  const finish = Promise.withResolvers();
  const failed = P.gen(function* () {
    yield* A.defer(() => finish.promise);
    yield* A.wait(() => waiting.promise);
    return yield* body;
  });
  const fetch = handle(http, () =>
    P.gen(function* () {
      yield* A.defer(async () => {
        events.push("released");
      });
      try {
        yield* A.wait(
          signal =>
            new Promise((_, reject) => {
              signal.addEventListener(
                "abort",
                () => {
                  aborted.resolve(signal.reason);
                  reject(signal.reason);
                },
                { once: true },
              );
              waiting.resolve();
            }),
        );
        events.push("late write");
      } finally {
        events.push("finally");
      }
    }),
  );
  const sibling = pipe(cost({ item: "tea", count: 2 }), online, fetch);
  const pair = A.both(sibling, failed).then(result => {
    events.push("settled");
    return result;
  });
  const reason = await aborted.promise;
  assert.deepEqual(reason, primary);
  assert.ok(!events.includes("settled"));
  finish.resolve();
  assert.deepEqual(await pair, [cancellation(primary), primary]);
  assert.deepEqual(events, ["finally", "released", "settled"]);
}
const done = value => ({ _tag: "Done", value });
assert.deepEqual(
  await A.both(
    A.wait(async () => 1),
    P.succeed(2),
  ),
  [done(1), done(2)],
);

// Abort after promise fulfillment but before the runner can resume.
const gate = Promise.withResolvers();
const controller = new AbortController();
const pending = A.run(
  P.gen(function* () {
    yield* A.wait(() => gate.promise);
    assert.fail("resumed after cancellation");
  }),
  controller.signal,
);
gate.resolve();
controller.abort("race");
assert.deepEqual(await pending, cancellation("race"));

// The primary result is fixed when cleanup starts. Abort cannot
// interrupt the finalizer, which receives no aborted signal.
const late = new AbortController();
const started = Promise.withResolvers();
const released = Promise.withResolvers();
const exit = A.run(
  P.gen(function* () {
    yield* A.defer(() => {
      started.resolve();
      return released.promise;
    });
    return 3;
  }),
  late.signal,
);
await started.promise;
late.abort();
released.resolve();
assert.deepEqual(await exit, done(3));

// A raw yield while closing is unsupported. Calling next here could
// restart the caller of nested, even after the typed failure.
const nested = P.gen(function* () {
  try {
    yield* fail;
  } finally {
    yield* A.wait(async () => assert.fail("unexpected wait"));
  }
});
const events = [];
const result = await A.run(
  P.gen(function* () {
    yield* A.defer(async () => {
      events.push("released");
    });
    yield* nested;
    events.push("late write");
  }),
);
assert.equal(result._tag, "CleanupFailed");
assert.equal(result.primary, fail);
assert.match(result.errors[0].message, /during cleanup/);
assert.deepEqual(events, ["released"]);
// External cancellation reaches both branches. An unrelated rejection
// racing with abort remains a defect rather than disappearing.
const parent = new AbortController();
const left = Promise.withResolvers();
const right = Promise.withResolvers();
const abortable = (name, ready) =>
  P.gen(function* () {
    yield* A.defer(async () => {
      events.push(name);
    });
    yield* A.wait(
      signal =>
        new Promise((_, reject) => {
          signal.addEventListener("abort", () => reject(signal.reason), {
            once: true,
          });
          ready.resolve();
        }),
    );
  });
events.length = 0;
const children = A.both(
  abortable("a", left),
  abortable("b", right),
  parent.signal,
);
await Promise.all([left.promise, right.promise]);
parent.abort("external");
assert.deepEqual(await children, [
  cancellation("external"),
  cancellation("external"),
]);
assert.deepEqual(events.sort(), ["a", "b"]);
const conflict = new AbortController();
const other = A.run(
  A.wait(async () => {
    conflict.abort("stop");
    throw crash;
  }),
  conflict.signal,
);
assert.deepEqual(await other, { _tag: "Defect", error: crash });

// Closing a generator may itself throw. Keep the original rejection and
// continue through a rejecting finalizer to the last successful one.
const last = [];
const closeError = Error("closing");
const releaseError = Error("release");
const faulty = P.gen(function* () {
  yield* A.defer(() => {
    last.push("ran");
  });
  yield* A.defer(async () => {
    throw releaseError;
  });
  try {
    return yield* rejection;
  } finally {
    throw closeError;
  }
});
assert.deepEqual(await A.run(faulty), {
  _tag: "CleanupFailed",
  primary: { _tag: "Defect", error: crash },
  errors: [closeError, releaseError],
});
assert.deepEqual(last, ["ran"]);
clearTimeout(watchdog);
console.log(
  "Sibling cancellation, join, completion races and closing yields passed",
);
