import assert from "node:assert/strict";
import { setTimeout as sleep } from "node:timers/promises";
import { pipe } from "../do/pipe.ts";
import * as O from "../do/option.ts";
import { fail } from "../do/result.ts";
import * as Effects from "./effects.ts";
import {
  acquireRelease,
  addFinalizer,
  promise,
  scoped,
  sync,
  tryPromise,
} from "./effects.ts";
import {
  cancelled,
  cleanupFailed,
  defect,
  done,
  isCleanupFailed,
  isDefect,
  isDone,
} from "./exit.ts";
import { ensuring } from "./exits.ts";
import { handle, handleWith, operation } from "./handler.ts";
import { fn, gen, monad, succeed } from "./program.ts";
import { catchNone, catchTag } from "./recover.ts";
import { isFailure, isNone } from "./signals.ts";
import { run, runPromiseExit, runSyncExit } from "./run.ts";

const watchdog = setTimeout(() => {
  throw Error("Tracked witness stalled");
}, 10000);
const events = [];
const note = line => {
  events.push(line);
};
const say = line => sync(() => note(line));
const later = line =>
  promise(async signal => {
    assert.equal(signal.aborted, false, line);
    await null;
    note(line);
  });
const makeOperation = operation();
const log = makeOperation(Symbol("log"), "log");
const idle = makeOperation(Symbol("idle"), "idle");
const unrelated = handle(idle, () => assert.fail("idle was never asked"));
const failedCleanup = (primary, ...errors) => cleanupFailed(primary, errors);
const throwing = error =>
  sync(() => {
    throw error;
  });
const boom = Error("boom");
const spill = Error("spill");
const stop = fail({ _tag: "Stop" });
const expectRun = async (program, exit, ...expected) => {
  for (const attempt of ["first", "second"]) {
    assert.deepEqual(await runPromiseExit(program), exit, attempt);
    assert.deepEqual(events.splice(0), expected, attempt);
  }
};
/** Code after the helper, which a stop must never reach. */
const caller = helper =>
  gen(function* () {
    try {
      const value = yield* helper;
      note("caller");
      return value;
    } finally {
      note("caller closed");
    }
  });

// The synchronous and async handlers must give the same exits and order.
for (const answer of [say, later]) {
  const logged = program =>
    pipe(program, unrelated, handle(log, answer), unrelated);
  const cleaned = ensuring(
    gen(function* () {
      yield* log("first");
      yield* log("second");
      note("cleaned");
    }),
  );
  const order = ["first", "second", "cleaned"];

  // Rule 1. Nothing runs after an exit except cleanup, inside out.
  await expectRun(
    logged(caller(cleaned(succeed(1)))),
    done(1),
    ...order,
    "caller",
    "caller closed",
  );
  await expectRun(
    logged(caller(cleaned(stop))),
    stop,
    ...order,
    "caller closed",
  );
  await expectRun(
    logged(caller(cleaned(throwing(boom)))),
    defect(boom),
    ...order,
    "caller closed",
  );
  const twice = pipe(stop, cleaned, caller);
  await expectRun(
    logged(caller(cleaned(twice))),
    stop,
    ...order,
    "caller closed",
    ...order,
    "caller closed",
  );

  // The same when a wrapper that must close sits between helper and caller.
  const wrappers = [
    unrelated,
    scoped,
    ensuring(succeed(0)),
    body =>
      pipe(
        body,
        catchTag("Other", () => assert.fail("wrong tag")),
      ),
  ];
  for (const wrap of wrappers)
    await expectRun(
      logged(caller(wrap(cleaned(stop)))),
      stop,
      ...order,
      "caller closed",
    );

  // A plain finally that throws is a cleanup error.
  const throwsPlainly = gen(function* () {
    try {
      yield* stop;
    } finally {
      throw boom;
    }
  });
  await expectRun(throwsPlainly, failedCleanup(stop, boom));

  // Rule 2. A plain finally may ask only on a normal exit.
  const plain = body =>
    gen(function* () {
      try {
        return yield* body;
      } finally {
        yield* log("asked");
      }
    });
  await expectRun(logged(plain(succeed(1))), done(1), "asked");
  const refused = await runPromiseExit(logged(caller(plain(stop))));
  assert.ok(isCleanupFailed(refused));
  assert.equal(refused.primary, stop);
  assert.equal(refused.errors.length, 1);
  assert.match(refused.errors[0].message, /Use ensuring/);
  assert.deepEqual(events.splice(0), ["caller closed"]);

  // Recovery closes the program first, and its caller stays closed.
  const recovered = pipe(
    caller(cleaned(stop)),
    catchTag("Stop", () => log("recovered")),
  );
  await expectRun(
    logged(caller(recovered)),
    done(undefined),
    ...order,
    "caller closed",
    "recovered",
    "caller",
    "caller closed",
  );
  const other = pipe(
    cleaned(stop),
    catchTag("Other", () => assert.fail("wrong tag")),
    catchNone(() => assert.fail("nothing was missing")),
  );
  await expectRun(logged(other), stop, ...order);
  await expectRun(
    pipe(
      O.none(),
      catchNone(() => succeed(0)),
    ),
    done(0),
  );

  // Rule 3. A handler that stops during cleanup is a cleanup error.
  const stopping = handle(log, () => stop);
  const inside = pipe(
    ensuring(log("x"))(O.none()),
    stopping,
    catchTag("Stop", () => assert.fail("cleanup is not this exit")),
  );
  const mixed = await runPromiseExit(inside);
  assert.ok(isNone(mixed.primary));
  assert.equal(mixed.errors[0].cause, stop);

  // After a success, the same stop makes the cleanup fail.
  const spoiled = pipe(
    ensuring(log("x"))(succeed(1)),
    stopping,
    catchTag("Stop", () => assert.fail("cleanup is not this exit")),
  );
  const failed = await runPromiseExit(spoiled);
  assert.ok(isDefect(failed));
  assert.equal(failed.error.value, 1);
  assert.equal(failed.error.errors[0].cause, stop);

  // Rule 4. An error is thrown at the step that asked, through any wrapper.
  for (const wrap of [
    body => body,
    scoped,
    ensuring(succeed(0)),
    unrelated,
    body =>
      pipe(
        body,
        catchTag("Stop", () => assert.fail()),
      ),
  ])
    for (const cause of [
      throwing(boom),
      promise(async () => {
        throw boom;
      }),
      pipe(
        log("x"),
        handle(log, () => throwing(boom)),
      ),
    ]) {
      const catching = gen(function* () {
        try {
          yield* wrap(cause);
        } catch (error) {
          assert.equal(error, boom);
          return "caught";
        }
      });
      await expectRun(catching, done("caught"));
    }
  const clause = gen(function* () {
    try {
      yield* log("x");
    } catch (error) {
      return error;
    }
  });
  await expectRun(
    pipe(
      clause,
      handle(log, () => throwing(boom)),
    ),
    done(boom),
  );

  // Rule 5. Each error is reported once.
  const spilling = ensuring(throwing(spill));
  await expectRun(spilling(stop), failedCleanup(stop, spill));
  await expectRun(spilling(throwing(boom)), failedCleanup(defect(boom), spill));
  const survived = gen(function* () {
    try {
      yield* spilling(throwing(boom));
    } catch (error) {
      assert.equal(error, boom);
    }
    return "cached";
  });
  await expectRun(survived, failedCleanup(done("cached"), spill));
  const afterSuccess = scoped(
    gen(function* () {
      yield* addFinalizer(throwing(boom));
      yield* addFinalizer(log("between"));
      yield* addFinalizer(throwing(spill));
      return 7;
    }),
  );
  const lost = await runPromiseExit(logged(caller(afterSuccess)));
  assert.ok(isDefect(lost));
  assert.equal(lost.error.name, "CleanupError");
  assert.equal(lost.error.value, 7);
  assert.deepEqual(lost.error.errors, [spill, boom]);
  assert.deepEqual(events.splice(0), ["between", "caller closed"]);

  // Rule 6. Scopes release newest first. A handler's resource outlives the
  // block that asked for it.
  const file = name =>
    acquireRelease(
      gen(function* () {
        yield* log("open " + name);
        return name;
      }),
      opened => log("close " + opened),
    );
  const connect = makeOperation(Symbol("connect"), "connect");
  const app = gen(function* () {
    const inner = scoped(
      gen(function* () {
        yield* file("a");
        yield* file("b");
        return yield* connect();
      }),
    );
    note("use " + (yield* inner));
  });
  await expectRun(
    logged(scoped(handle(connect, () => file("db"))(app))),
    done(undefined),
    "open a",
    "open b",
    "open db",
    "close b",
    "close a",
    "use db",
    "close db",
  );
}

// Rule 7. Cancellation.
{
  const controller = new AbortController();
  const opened = Promise.withResolvers();
  const started = Promise.withResolvers();
  const program = pipe(
    gen(function* () {
      yield* addFinalizer(later("older"));
      yield* acquireRelease(
        promise(() => {
          started.resolve();
          return opened.promise;
        }),
        name => later("close " + name),
      );
      note("used");
    }),
    ensuring(later("ensured")),
    scoped,
  );
  const pending = runPromiseExit(caller(program), controller.signal);
  await started.promise;
  controller.abort("stop");
  controller.abort("again");
  opened.resolve("file");
  assert.deepEqual(await pending, cancelled("stop"));
  assert.deepEqual(events.splice(0), [
    "ensured",
    "close file",
    "older",
    "caller closed",
  ]);
}
for (const [start, isCancelled] of [
  [signal => sleep(5000, 0, { signal }), true],
  [
    signal =>
      new Promise((_, reject) => {
        signal.addEventListener("abort", () => reject(signal.reason));
      }),
    true,
  ],
  [
    signal =>
      new Promise((_, reject) => {
        signal.addEventListener("abort", () => reject(boom));
      }),
    false,
  ],
]) {
  const controller = new AbortController();
  const reason = Error("left");
  const tried = tryPromise({ try: start, catch: () => "typed" });
  const pending = runPromiseExit(tried, controller.signal);
  controller.abort(reason);
  const exit = await pending;
  if (isCancelled) assert.deepEqual(exit, cancelled(reason));
  else assert.deepEqual(exit, defect(boom));
}
{
  // Aborted while cleanup waits. Cleanup finishes and the caller stays closed.
  const controller = new AbortController();
  const cleaning = gen(function* () {
    controller.abort("during");
    yield* later("finished");
  });
  const exit = await runPromiseExit(
    caller(ensuring(cleaning)(succeed(1))),
    controller.signal,
  );
  assert.deepEqual(exit, cancelled("during"));
  assert.deepEqual(events.splice(0), ["finished", "caller closed"]);
}

{
  // Aborted while a recovery closes its program. The rest still closes, and
  // the recovery never starts.
  const controller = new AbortController();
  const aborting = gen(function* () {
    controller.abort("closing");
    yield* later("cleaned");
  });
  const program = pipe(
    gen(function* () {
      yield* addFinalizer(later("released"));
      yield* ensuring(aborting)(stop);
    }),
    scoped,
    catchTag("Stop", () => assert.fail("recovered after the abort")),
  );
  const exit = await runPromiseExit(caller(program), controller.signal);
  assert.deepEqual(exit, cancelled("closing"));
  assert.deepEqual(events.splice(0), ["cleaned", "released", "caller closed"]);
}
{
  // A program that aborts itself never starts its next wait.
  const controller = new AbortController();
  const program = gen(function* () {
    controller.abort("self");
    yield* promise(async () => note("started"));
  });
  assert.deepEqual(
    await runPromiseExit(program, controller.signal),
    cancelled("self"),
  );
  assert.deepEqual(events.splice(0), []);
}

// One resource at a time when each turn of a loop has a scope.
{
  let live = 0;
  let peak = 0;
  const one = acquireRelease(
    sync(() => {
      peak = Math.max(peak, ++live);
    }),
    () => sync(() => live--),
  );
  const loop = gen(function* () {
    for (let i = 0; i < 1000; i++) yield* scoped(one);
  });
  runSyncExit(loop);
  assert.deepEqual([live, peak], [0, 1]);
}

// A handler that changes the result starts each run with fresh state.
const collect = handleWith(log, () => {
  const lines = [];
  return {
    answer: line => succeed(void lines.push(line)),
    result: value => ({ value, lines }),
  };
});
const chatty = fn(function* chatty(name) {
  yield* log(name);
  return name.length;
});
for (const _ of [1, 2])
  assert.deepEqual(
    run(collect(chatty("tea"))),
    done({ value: 3, lines: ["tea"] }),
  );
// The monad laws, on programs that return, log or stop.
for (const source of [succeed(2), chatty("tea"), stop]) {
  const first = value =>
    pipe(
      log("first"),
      monad.map(() => value + 1),
    );
  const second = value => (value > 3 ? stop : succeed(value * 2));
  const both = value => pipe(first(value), monad.flatMap(second));
  const same = (left, right) =>
    assert.deepEqual(run(collect(left)), run(collect(right)));
  same(pipe(source, monad.flatMap(monad.of)), source);
  same(pipe(monad.of(2), monad.flatMap(first)), first(2));
  same(
    pipe(source, monad.flatMap(first), monad.flatMap(second)),
    pipe(source, monad.flatMap(both)),
  );
}
const parsed = Effects.try({ try: () => JSON.parse("{"), catch: () => "bad" });
assert.equal(runSyncExit(parsed).error, "bad");

// Rule 9. Five hundred levels of any one wrapper.
const nest = (depth, wrap, body) => {
  let program = body;
  for (let i = 0; i < depth; i++) program = wrap(program);
  return program;
};
for (const [name, wrap] of Object.entries({
  blocks: body =>
    gen(function* () {
      return yield* body;
    }),
  handlers: unrelated,
  scopes: scoped,
  ensuring: ensuring(succeed(0)),
  recovery: body =>
    pipe(
      body,
      catchTag("Other", () => succeed(0)),
    ),
}))
  for (const body of [later("deep"), stop]) {
    const exit = await runPromiseExit(nest(500, wrap, body));
    assert.ok(body === stop ? isFailure(exit) : isDone(exit), name);
    events.length = 0;
  }
clearTimeout(watchdog);
console.log(
  "Tracked effects, recovery, cleanup, scopes and cancellation passed",
);
