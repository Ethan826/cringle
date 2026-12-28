// Counterexamples from three reviews of the design. Each one broke the prototype
// on 2026-12-27. See findings F10 to F32 and F39 in docs/findings.md.
import assert from "node:assert/strict";
import { test } from "node:test";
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
} from "./exit.ts";
import { ensuring } from "./exits.ts";
import { handle, operation } from "./handler.ts";
import { gen, succeed } from "./program.ts";
import * as Recover from "./recover.ts";
import { catchTag } from "./recover.ts";
import { runPromiseExit, runSyncExit } from "./run.ts";

const journal = () => {
  const events = [];
  const note = line => {
    events.push(line);
  };
  return { events, note, say: line => sync(() => note(line)) };
};
const boom = Error("boom");
const stop = fail({ _tag: "Stop" });
const fileIn = ({ note, say }, name) =>
  acquireRelease(
    sync(() => {
      note(`open ${name}`);
      return name;
    }),
    opened => say(`close ${opened}`),
  );

const makeIdle = () =>
  handle(operation()("idle"), () => assert.fail("not asked"));
const withBlock = body =>
  gen(function* () {
    return yield* body;
  });

test("B3: a resource opened to open another closes after it", () => {
  const log = journal();
  const cursor = gen(function* () {
    yield* fileIn(log, "database");
    return yield* fileIn(log, "cursor");
  });
  runSyncExit(scoped(cursor));
  const expected = ["open database", "open cursor", "close cursor"];
  assert.deepEqual(log.events, [...expected, "close database"]);
});

test("B4: no open starts after the program was canceled", async () => {
  const log = journal();
  const work = () => log.note("opened");
  for (const open of [sync(work), promise(async () => work())]) {
    const controller = new AbortController();
    const body = gen(function* () {
      controller.abort("self");
      yield* acquireRelease(open, () => log.say("closed"));
    });
    const exit = await runPromiseExit(scoped(body), controller.signal);
    assert.deepEqual(exit, cancelled("self"));
    assert.deepEqual(log.events, []);
  }
});

test("F19: no code of the program runs between an abort and cleanup", async () => {
  const opens = {
    sync: work => sync(work),
    promise: work => promise(async () => work()),
    try: work => Effects.try({ try: work, catch: () => "typed" }),
    tryPromise: work =>
      tryPromise({ try: async () => work(), catch: () => "typed" }),
  };
  for (const [name, open] of Object.entries(opens)) {
    const log = journal();
    const controller = new AbortController();
    const opened = open(() => {
      controller.abort("opening");
      return "file";
    });
    const body = gen(function* () {
      const file = acquireRelease(opened, () => log.say("closed"));
      log.note(`received ${yield* file}`);
      return yield* stop;
    });
    const exit = await runPromiseExit(scoped(body), controller.signal);
    assert.deepEqual(exit, cancelled("opening"), name);
    assert.deepEqual(log.events, ["closed"], name);
  }
});

test("F21: a rejection that throws when read cannot stop cleanup", async () => {
  class Hostile extends Error {
    get name() {
      throw Error("name was read");
    }
  }
  const revoked = Proxy.revocable({}, {});
  revoked.revoke();
  for (const error of [new Hostile(), revoked.proxy, undefined, null, 0]) {
    const log = journal();
    const controller = new AbortController();
    const body = gen(function* () {
      yield* fileIn(log, "file");
      yield* promise(async () => {
        controller.abort("reason");
        throw error;
      });
    });
    const exit = await runPromiseExit(scoped(body), controller.signal);
    assert.ok(isDefect(exit));
    assert.ok(Object.is(exit.error, error));
    assert.deepEqual(log.events, ["open file", "close file"]);
  }
});

test("F22: a plain finally may ask while a throw passes, not after a stop", async () => {
  const thrown = gen(function* () {
    throw boom;
  });
  const rejected = promise(async () => {
    throw boom;
  });
  for (const [body, isRefused] of [
    [succeed(1), false],
    [thrown, false],
    [rejected, false],
    [stop, true],
  ]) {
    const log = journal();
    const program = gen(function* () {
      try {
        return yield* body;
      } finally {
        yield* log.say("asked");
      }
    });
    const exit = await runPromiseExit(program);
    assert.equal(isCleanupFailed(exit), isRefused);
    assert.deepEqual(log.events, isRefused ? [] : ["asked"]);
  }
});

test("F24: a function can be a tagged error", () => {
  const callable = Object.assign(() => 0, { _tag: "Read" });
  const recover = catchTag("Read", () => succeed("recovered"));
  assert.deepEqual(runSyncExit(recover(fail(callable))), done("recovered"));
});

test("B5: a release that cannot be built is a failed release", () => {
  const log = journal();
  const resource = acquireRelease(log.say("open"), () => {
    throw boom;
  });
  const body = gen(function* () {
    yield* addFinalizer(log.say("older"));
    yield* resource;
    log.note("used");
    return 7;
  });
  const exit = runSyncExit(scoped(body));
  assert.equal(exit.error.name, "CleanupError");
  assert.equal(exit.error.value, 7);
  assert.deepEqual(exit.error.errors, [boom]);
  assert.deepEqual(log.events, ["open", "used", "older"]);
});

test("Recovery is chosen, then cleanup runs, then the callback", () => {
  const log = journal();
  const body = ensuring(log.say("cleanup"))(stop);
  const recover = catchTag("Stop", () => {
    log.note("callback");
    return log.say("replacement");
  });
  runSyncExit(recover(body));
  assert.deepEqual(log.events, ["cleanup", "callback", "replacement"]);
  const throwing = catchTag("Stop", () => {
    throw boom;
  });
  assert.deepEqual(runSyncExit(throwing(body)), defect(boom));
});

test("Catching a cleanup error discharges it, and only it", () => {
  const spill = Error("spill");
  const failing = sync(() => {
    throw spill;
  });
  const catching = program =>
    gen(function* () {
      try {
        return yield* program;
      } catch {
        return "fallback";
      }
    });
  const afterSuccess = scoped(addFinalizer(failing));
  assert.deepEqual(runSyncExit(catching(afterSuccess)), done("fallback"));
  const afterThrow = scoped(
    gen(function* () {
      yield* addFinalizer(failing);
      throw boom;
    }),
  );
  const exit = runSyncExit(catching(afterThrow));
  assert.ok(isCleanupFailed(exit));
  assert.deepEqual(exit.primary, done("fallback"));
  assert.deepEqual(exit.errors, [spill]);
});

test("F26: a tag that cannot be read is a defect, after cleanup", () => {
  const unreadable = Error("unreadable");
  const error = {
    get _tag() {
      throw unreadable;
    },
  };
  const log = journal();
  const body = gen(function* () {
    yield* fileIn(log, "file");
    return yield* fail(error);
  });
  const recover = catchTag("Read", () => assert.fail("it did not match"));
  assert.deepEqual(runSyncExit(recover(scoped(body))), defect(unreadable));
  assert.deepEqual(log.events, ["open file", "close file"]);
});

test("F27: catch receives an error that has no tag", () => {
  const recover = Recover.catch(({ message }) => succeed(message));
  assert.deepEqual(
    runSyncExit(recover(fail({ message: "plain" }))),
    done("plain"),
  );
});

test("F28: a forged step opens nothing", () => {
  const log = journal();
  const genuine = sync(() => log.note("opened"));
  const inherited = Object.create(genuine);
  const copied = { ...genuine, taking: () => genuine };
  for (const forged of [inherited, copied]) {
    const program = scoped(acquireRelease(forged, () => log.say("closed")));
    assert.ok(isDefect(runSyncExit(program)));
    assert.deepEqual(log.events, []);
  }
});

test("F31: plain code may finish after it cancels its own run", async () => {
  const controller = new AbortController();
  const log = journal();
  const returning = gen(function* () {
    controller.abort("self");
    log.note("finished");
    return 1;
  });
  assert.deepEqual(await runPromiseExit(returning, controller.signal), done(1));
  assert.deepEqual(log.events, ["finished"]);
});

test("F32: an error survives an abort from the program itself", async () => {
  const unreadable = Error("unreadable");
  const hostile = {
    get _tag() {
      throw unreadable;
    },
  };
  const recover = catchTag("Other", () => assert.fail("it did not match"));
  for (const [ending, error] of [
    [boom, boom],
    [fail(hostile), unreadable],
  ]) {
    const controller = new AbortController();
    const inner = gen(function* () {
      if (ending === boom) throw boom;
      return yield* ending;
    });
    const program = gen(function* () {
      controller.abort("self");
      return yield* recover(inner);
    });
    const exit = await runPromiseExit(program, controller.signal);
    assert.deepEqual(exit, defect(error));
  }
});

test("F16 and F33: one key has one operation", () => {
  const make = operation();
  const channel = () => make("channel");
  const first = channel();
  const answer = handle(first, () => succeed(1));
  assert.deepEqual(runSyncExit(answer(first("A"))), done(1));
  assert.throws(channel, /already has an operation/);
  for (const key of ["cringle/IO", "cringle/Async", "cringle/Scope"])
    assert.throws(() => make(key), /already has an operation/);
});

test("F34: nobody can build a step through its constructor", () => {
  const genuine = sync(() => assert.fail("it opened"));
  const { constructor: Reached } = genuine;
  for (const token of [undefined, () => genuine, Symbol("step")])
    assert.throws(() => new Reached(token, () => genuine), /Only the library/);
});

test("Rule 11: 500 wrappers of mixed kinds", async () => {
  const idle = makeIdle();
  const other = catchTag("Other", () => assert.fail("wrong tag"));
  const kinds = [scoped, idle, other, ensuring(succeed(0)), withBlock];
  for (const [body, expected] of [
    [promise(async () => 1), done(1)],
    [stop, stop],
  ]) {
    const nested = Array.from({ length: 500 }).reduce(
      (program, _, level) => kinds[level % kinds.length](program),
      body,
    );
    assert.deepEqual(await runPromiseExit(nested), expected);
  }
});

const ask = operation()("question");

// The clause of a handler runs `after` and throws in a plain finally. The
// program that asked would catch that error and go on.
const clauseThrows = async after => {
  const log = journal();
  const controller = new AbortController();
  const clause = gen(function* () {
    try {
      yield* after(controller);
    } finally {
      throw boom;
    }
  });
  const asker = gen(function* () {
    try {
      yield* ask(0);
    } catch {
      log.note("caught");
    } finally {
      log.note("cleanup");
    }
    log.note("goes on");
  });
  const program = handle(ask, () => clause)(asker);
  const exit = await runPromiseExit(program, controller.signal);
  return { events: log.events, exit };
};

test("F39: a clause that throws while it closes leaves the asker closed", async () => {
  const withError = primary => cleanupFailed(primary, [boom]);
  for (const [after, primary] of [
    [({ abort }) => promise(async () => abort("why")), cancelled("why")],
    [() => stop, stop],
  ])
    assert.deepEqual(
      await clauseThrows(controller =>
        after({ abort: reason => controller.abort(reason) }),
      ),
      { events: ["cleanup"], exit: withError(primary) },
    );
  // Control. In an ordinary run, the asker catches the error and goes on.
  assert.deepEqual(await clauseThrows(() => promise(async () => 1)), {
    events: ["caught", "cleanup", "goes on"],
    exit: done(undefined),
  });
});
