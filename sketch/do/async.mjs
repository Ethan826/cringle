import assert from "node:assert/strict";
import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import * as R from "./result.ts";
import * as O from "./option.ts";
import * as A from "./async.ts";
import { handle } from "./handler.ts";
import { classified, online, cost, http, fixed } from "./price.ts";

const watchdog = setTimeout(() => {
  throw Error("Async witness stalled");
}, 5000);
const done = value => ({ _tag: "Done", value });
const cancel = reason => ({ _tag: "Cancelled", reason });
const defect = error => ({ _tag: "Defect", error });
const boom = Error("lookup");
const events = [];
const check = (...expected) => assert.deepEqual(events.splice(0), expected);
const deferred = name =>
  A.defer(async () => {
    events.push(name);
  });

// Resolve requests made by a price clause through the ordinary handler.
const lookup = reply =>
  handle(http, item =>
    A.wait(async signal => {
      assert.equal(signal.aborted, false);
      events.push(item);
      return reply;
    }),
  );
const tea = cost({ item: "tea", count: 3 });
const priced = pipe(tea, online, lookup(R.succeed(4)));
check();
assert.deepEqual(await A.run(priced), done(12));
assert.deepEqual(await A.run(priced), done(12));
check("tea", "tea");
assert.deepEqual(
  await pipe(tea, classified, lookup(R.fail("BadCount")), A.run),
  R.fail("Unavailable"),
);
check("tea");

const stopped = R.fail("BadCount");
const rejected = A.wait(async () => {
  throw boom;
});
const thrown = P.gen(function* () {
  throw boom;
});
for (const [body, expected] of [
  [P.succeed(1), done(1)],
  [O.none(), O.none()],
  [stopped, stopped],
  [rejected, defect(boom)],
  [thrown, defect(boom)],
]) {
  const scope = P.gen(function* () {
    yield* deferred("outer");
    yield* deferred("inner");
    try {
      return yield* body;
    } finally {
      events.push("finally");
    }
  });
  assert.deepEqual(await pipe(scope, fixed(4), A.run), expected);
  check("finally", "inner", "outer");
}

// Each run owns a fresh resource. Never release an acquisition that failed.
const resource = P.gen(function* () {
  const file = yield* A.acquire(
    async () => ({ open: true }),
    async f => {
      assert.equal(f.open, true);
      f.open = false;
      events.push("closed");
    },
  );
  assert.equal(file.open, true);
  return file;
});
const a = await A.run(resource);
const b = await A.run(resource);
assert.deepEqual(a, done({ open: false }));
assert.deepEqual(b, done({ open: false }));
assert.notEqual(a.value, b.value);
check("closed", "closed");
const failedOpen = A.acquire(
  async () => {
    throw boom;
  },
  () => events.push("unexpected release"),
);
assert.deepEqual(await A.run(failedOpen), defect(boom));
check();

// Already cancelled, cancellation during acquisition, and a late reply.
const before = new AbortController();
before.abort("before");
assert.deepEqual(await A.run(priced, before.signal), cancel("before"));
check();
const controlled = new AbortController();
const started = Promise.withResolvers();
const opened = Promise.withResolvers();
const closing = Promise.withResolvers();
const released = Promise.withResolvers();
const using = P.gen(function* () {
  yield* deferred("last");
  try {
    yield* A.acquire(
      signal => {
        signal.addEventListener("abort", () => events.push("abort"), {
          once: true,
        });
        started.resolve();
        return opened.promise;
      },
      async file => {
        events.push("release " + file);
        closing.resolve();
        await released.promise;
      },
    );
    events.push("write");
  } finally {
    events.push("finally");
  }
});
const pending = A.run(pipe(using, fixed(1)), controlled.signal).then(exit => {
  events.push("settled");
  return exit;
});
await started.promise;
controlled.abort("stop");
controlled.abort("again");
await Promise.resolve();
check("abort");
opened.resolve("file");
await closing.promise;
check("finally", "release file");
released.resolve();
assert.deepEqual(await pending, cancel("stop"));
check("last", "settled");

// All releases run and both failures survive, in execution order.
const first = Error("inner");
const second = Error("outer");
const broken = P.gen(function* () {
  yield* deferred("still ran");
  yield* A.defer(() => {
    throw second;
  });
  yield* A.defer(async () => {
    throw first;
  });
  return yield* stopped;
});
assert.deepEqual(await A.run(broken), {
  _tag: "CleanupFailed",
  primary: stopped,
  errors: [first, second],
});
check("still ran");
clearTimeout(watchdog);
console.log(
  "Async price, nested exits, acquisition race and failing releases passed",
);
