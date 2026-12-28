// Counterexamples from the review of the second design draft. Each one broke
// the prototype on 2026-12-27. See findings F10 to F16 in docs/findings.md.
import assert from "node:assert/strict";
import { test } from "node:test";
import { fail } from "../do/result.ts";
import { acquireRelease, addFinalizer, promise } from "./effects.ts";
import { scoped, sync } from "./effects.ts";
import { cancelled, defect, done, isCleanupFailed } from "./exit.ts";
import { ensuring } from "./exits.ts";
import { handle, operation } from "./handler.ts";
import { gen, succeed } from "./program.ts";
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
const fileIn = ({ say }, name, before = succeed(undefined)) =>
  acquireRelease(
    gen(function* () {
      yield* before;
      yield* say(`open ${name}`);
      return name;
    }),
    opened => say(`close ${opened}`),
  );

const makeIdle = () =>
  handle(operation()(Symbol("idle"), "idle"), () => assert.fail("not asked"));
const withBlock = body =>
  gen(function* () {
    return yield* body;
  });

test("B3: a resource opened during an open closes after it", () => {
  const log = journal();
  const cursor = fileIn(log, "cursor", fileIn(log, "database"));
  runSyncExit(scoped(cursor));
  const expected = ["open database", "open cursor", "close cursor"];
  assert.deepEqual(log.events, [...expected, "close database"]);
});

test("B4: no open starts after the program was canceled", async () => {
  for (const step of [say => say("opened"), say => promise(async () => say)]) {
    const log = journal();
    const controller = new AbortController();
    const body = gen(function* () {
      controller.abort("self");
      yield* acquireRelease(
        gen(function* () {
          yield* step(log.say);
          log.note("started");
        }),
        () => log.say("closed"),
      );
    });
    const exit = await runPromiseExit(scoped(body), controller.signal);
    assert.deepEqual(exit, cancelled("self"));
    assert.deepEqual(log.events, []);
  }
});

test("B4: a second wait of one open does not start", async () => {
  const log = journal();
  const controller = new AbortController();
  const body = acquireRelease(
    gen(function* () {
      yield* promise(async () => controller.abort("first"));
      yield* promise(async () => log.note("second wait"));
    }),
    () => log.say("closed"),
  );
  const exit = await runPromiseExit(scoped(body), controller.signal);
  assert.deepEqual(exit, cancelled("first"));
  assert.deepEqual(log.events, []);
});

test("B4: an outer open never receives an inner resource", async () => {
  const log = journal();
  const controller = new AbortController();
  const inner = acquireRelease(
    promise(async () => {
      controller.abort("inner");
      return "inner";
    }),
    name => log.say(`close ${name}`),
  );
  const outer = acquireRelease(
    gen(function* () {
      log.note(`received ${yield* inner}`);
    }),
    () => log.say("close outer"),
  );
  const exit = await runPromiseExit(scoped(outer), controller.signal);
  assert.deepEqual(exit, cancelled("inner"));
  assert.deepEqual(log.events, ["close inner"]);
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

test("One symbol names one operation", () => {
  const key = Symbol("shared");
  const make = operation();
  make(key, "first");
  assert.throws(() => make(key, "second"), /already/);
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
