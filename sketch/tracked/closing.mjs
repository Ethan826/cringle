// What a plain finally does while its program closes, and which exit a thrown
// abort reason gives. See findings F35, F36, F38 and F40 in docs/findings.md.
import assert from "node:assert/strict";
import { test } from "node:test";
import { fail } from "../do/result.ts";
import {
  acquireRelease,
  addFinalizer,
  promise,
  scoped,
  sync,
} from "./effects.ts";
import { cancelled, cleanupFailed, defect, done } from "./exit.ts";
import { CleanupError, ensuring } from "./exits.ts";
import { handle, operation } from "./handler.ts";
import { gen, succeed } from "./program.ts";
import { catchTag } from "./recover.ts";
import { runPromiseExit, runSyncExit } from "./run.ts";

const ask = operation()("closing");
const stop = fail({ _tag: "Stop" });
const first = Error("first");
const second = Error("second");
const throws = error =>
  sync(() => {
    throw error;
  });
/** Throws in plain code, without a request. */
const raises = error =>
  gen(function* () {
    throw error;
  });
const idle = succeed(0);
/** A step that opens something. */
const open = sync(() => 0);
/** Stops, and runs `last` in a plain finally while the program closes. */
const stopThen = last =>
  gen(function* () {
    try {
      yield* stop;
    } finally {
      yield* last;
    }
  });
/** The errors of an exit, with the library's own named by their message. */
const listed = exit => exit.errors?.map(error => error.message) ?? [];
const endedEarly = /finally ended early/;

test("F35: an error of ensuring in a closing finally is listed", () => {
  const exit = runSyncExit(stopThen(ensuring(throws(first))(idle)));
  assert.deepEqual(exit.primary, stop);
  const [failed, early, ...rest] = exit.errors;
  assert.ok(failed instanceof CleanupError);
  assert.deepEqual(failed.errors, [first]);
  assert.match(early.message, endedEarly);
  assert.deepEqual(rest, []);
});

test("F35: an error of a release in a closing finally is listed", () => {
  // An open would make a request, and a closing finally refuses those.
  const exit = runSyncExit(stopThen(scoped(addFinalizer(throws(first)))));
  assert.deepEqual(exit.primary, stop);
  const [failed, early, ...rest] = exit.errors;
  assert.deepEqual(failed.errors, [first]);
  assert.match(early.message, endedEarly);
  assert.deepEqual(rest, []);
});

test("F35: ensuring lists an error that a closing finally throws", () => {
  const closing = gen(function* () {
    try {
      yield* stop;
    } finally {
      throw first;
    }
  });
  const expected = cleanupFailed(stop, [first]);
  assert.deepEqual(runSyncExit(closing), expected);
  assert.deepEqual(runSyncExit(ensuring(idle)(closing)), expected);
  assert.deepEqual(runSyncExit(scoped(ensuring(idle)(closing))), expected);
});

for (const [name, block] of [
  ["ensuring", ensuring(idle)(idle)],
  ["scoped", scoped(idle)],
  ["a recovery that recovers", catchTag("Stop", () => idle)(stop)],
])
  test(`F36: a closing finally that ends after ${name} says so`, () => {
    const events = [];
    const last = gen(function* () {
      yield* block;
      events.push("rest");
    });
    const exit = runSyncExit(stopThen(last));
    assert.deepEqual(events, []);
    assert.deepEqual(exit.primary ?? exit, stop);
    assert.equal(listed(exit).length, 1);
    assert.match(listed(exit)[0], endedEarly);
  });

test("F36: it says so when an abort arrives in the block's cleanup", async () => {
  const controller = new AbortController();
  const aborts = promise(async () => {
    controller.abort("why");
    throw first;
  });
  const recovered = catchTag(
    "Stop",
    () => idle,
  )(stopThen(scoped(addFinalizer(aborts))));
  const exit = await runPromiseExit(recovered, controller.signal);
  assert.deepEqual(exit.primary, cancelled("why"));
  const [failed, early, ...rest] = listed(exit);
  assert.equal(failed, "Cleanup failed after the block succeeded");
  assert.match(early, endedEarly);
  assert.deepEqual(rest, []);
});

test("F36, controls: nothing is reported where the finally reaches its end", () => {
  const events = [];
  const note = sync(() => events.push("rest"));
  const harmless = catchTag("Stop", () => idle)(idle);
  const last = gen(function* () {
    yield* harmless;
    events.push("rest");
  });
  assert.deepEqual(runSyncExit(stopThen(last)), stop);
  assert.deepEqual(events, ["rest"]);
  const returned = gen(function* () {
    try {
      return 1;
    } finally {
      yield* ensuring(idle)(idle);
      yield* note;
    }
  });
  assert.deepEqual(runSyncExit(returned), done(1));
  assert.deepEqual(events, ["rest", "rest"]);
});

test("F38: cleanup errors are listed in the order in which they were caught", () => {
  const recovers = catchTag("Stop", () => idle)(ensuring(throws(second))(stop));
  const program = gen(function* () {
    yield* acquireRelease(open, () => recovers);
    yield* acquireRelease(open, () => throws(first));
    yield* stop;
  });
  assert.deepEqual(
    runSyncExit(scoped(program)),
    cleanupFailed(stop, [first, second]),
  );
});

test("F38: an error of the block comes before the error of its cleanup", () => {
  const exit = runSyncExit(stopThen(ensuring(throws(second))(raises(first))));
  assert.deepEqual(exit.errors.slice(0, 2), [first, second]);
  assert.match(exit.errors[2].message, endedEarly);
});

test("F38: the order holds when an abort arrives during the releases", async () => {
  const controller = new AbortController();
  const recovers = catchTag("Stop", () => idle)(ensuring(throws(second))(stop));
  const aborts = promise(async () => controller.abort("why"));
  const program = gen(function* () {
    yield* addFinalizer(aborts);
    yield* addFinalizer(recovers);
    yield* addFinalizer(throws(first));
  });
  assert.deepEqual(
    await runPromiseExit(scoped(program), controller.signal),
    cleanupFailed(cancelled("why"), [first, second]),
  );
});

// Each wrapper runs a program that throws in a plain finally while it closes.
// The caller around the wrapper would catch that error and go on (rule 1).
const wrapped = {
  "the program of a recovery": program =>
    catchTag("Other", () => idle)(program),
  "the replacement of a recovery": program =>
    catchTag("Stop", () => program)(stop),
  ensuring: program => ensuring(idle)(program),
  scoped: program => scoped(program),
  "the clause of a handler": program => handle(ask, () => program)(ask(0)),
  "the program of a handler": program => handle(ask, () => idle)(program),
};
for (const [name, wrap] of Object.entries(wrapped))
  test(`F42: an error while ${name} closes leaves the caller closed`, async () => {
    const controller = new AbortController();
    const events = [];
    const failing = gen(function* () {
      try {
        yield* promise(async () => controller.abort("why"));
      } finally {
        throw first;
      }
    });
    const caller = gen(function* () {
      try {
        yield* wrap(failing);
      } catch {
        events.push("caught");
      }
      events.push("goes on");
    });
    const exit = await runPromiseExit(caller, controller.signal);
    assert.deepEqual(events, []);
    assert.deepEqual(exit, cleanupFailed(cancelled("why"), [first]));
  });

test("F40: an abort reason that the program throws ends as Cancelled", async () => {
  const reason = Error("why");
  const run = make => {
    const controller = new AbortController();
    const abort = () => controller.abort(reason);
    return runPromiseExit(make(abort), controller.signal);
  };
  const throwsAfter = (abort, error) =>
    gen(function* () {
      abort();
      throw error;
    });
  assert.deepEqual(
    await run(abort => throwsAfter(abort, reason)),
    cancelled(reason),
  );
  assert.deepEqual(
    await run(abort => ensuring(idle)(throwsAfter(abort, reason))),
    cancelled(reason),
  );
  const abortsLate = abort => ensuring(promise(async () => abort()));
  assert.deepEqual(
    await run(abort => abortsLate(abort)(throwsAfter(() => {}, reason))),
    cancelled(reason),
  );
  // Controls. Another error stays the defect, and so does the reason without
  // an abort.
  assert.deepEqual(
    await run(abort => throwsAfter(abort, first)),
    defect(first),
  );
  assert.deepEqual(
    await run(() => throwsAfter(() => {}, reason)),
    defect(reason),
  );
});

test("F44: an error keeps the place where a block first caught it", () => {
  const failing = close => ensuring(raises(close))(raises(first));
  const listedBy = cleanup => {
    const exit = runSyncExit(ensuring(cleanup)(stop));
    assert.deepEqual(exit.primary, stop);
    return exit.errors;
  };
  assert.deepEqual(listedBy(failing(second)), [first, second]);
  // Through one more block, whose own cleanup fails too.
  const third = Error("third");
  const nested = ensuring(raises(third))(failing(second));
  assert.deepEqual(listedBy(nested), [first, second, third]);
  // A scope is a block as well, and a string has no identity of its own.
  const release = scoped(
    gen(function* () {
      yield* addFinalizer(raises(second));
      throw "text";
    }),
  );
  assert.deepEqual(listedBy(release), ["text", second]);
});

test("F44: the same error thrown by two cleanups is listed twice", () => {
  const program = scoped(
    gen(function* () {
      yield* addFinalizer(raises(first));
      yield* addFinalizer(raises(second));
      yield* addFinalizer(ensuring(idle)(raises(first)));
      yield* stop;
    }),
  );
  assert.deepEqual(runSyncExit(program).errors, [first, second, first]);
});

test("F44: a cleanup that throws the error of the exit is listed in its place", () => {
  const failing = ensuring(raises(second))(raises(first));
  const exit = runSyncExit(ensuring(raises(first))(failing));
  assert.deepEqual(exit, cleanupFailed(defect(first), [second, first]));
});

test("F45: a stop in cleanup is listed, and its tag is never read", () => {
  let reads = 0;
  const unreadable = fail({
    get _tag() {
      reads += 1;
      throw Error("tag");
    },
  });
  const recovery = catchTag("Stop", () => idle);
  const failed = runSyncExit(recovery(ensuring(unreadable)(raises(first))));
  assert.deepEqual(failed.primary, defect(first));
  assert.deepEqual(listed(failed), ["Stop during cleanup"]);
  // The recovery itself closes this program.
  const stopped = runSyncExit(recovery(ensuring(unreadable)(stop)));
  assert.deepEqual(stopped.primary, done(0));
  assert.deepEqual(listed(stopped), ["Stop during cleanup"]);
  assert.equal(stopped.errors[0].cause, unreadable);
  assert.equal(reads, 0);
  // A control. Outside cleanup, the recovery has to read the tag (F26).
  const outside = runSyncExit(recovery(unreadable));
  assert.equal(outside.error.message, "tag");
});

test("A tag that changes when it is read again does not restart the program", () => {
  const tags = ["Other", "Stop"];
  const changing = fail({
    get _tag() {
      return tags.shift() ?? "Stop";
    },
  });
  let wentOn = false;
  const program = gen(function* () {
    // With yield*, the failure itself refuses to go on. This tests the recovery.
    yield changing;
    wentOn = true;
  });
  const exit = runSyncExit(catchTag("Stop", () => idle)(program));
  assert.equal(wentOn, false);
  assert.equal(exit._tag, "Defect");
});

test("F46: an abort ends a loop that only asks a pure handler", async () => {
  // Without a look after each answer, the loop would never end.
  const rounds = 1000;
  const run = async (clause, make = body => body) => {
    const controller = new AbortController();
    let round = 0;
    const loop = gen(function* () {
      while (round < rounds) {
        round += 1;
        if (round === 3) controller.abort("why");
        yield* ask(0);
      }
      return "went on";
    });
    const program = handle(ask, clause)(make(loop));
    const exit = await runPromiseExit(program, controller.signal);
    return { exit, round };
  };
  const pure = () => idle;
  const stopped = { exit: cancelled("why"), round: 3 };
  assert.deepEqual(await run(pure), stopped);
  assert.deepEqual(await run(pure, ensuring(idle)), stopped);
  assert.deepEqual(await run(pure, scoped), stopped);
  assert.deepEqual(
    await run(
      pure,
      catchTag("Stop", () => idle),
    ),
    stopped,
  );
  // A control: a step has always been a checkpoint.
  assert.deepEqual(await run(() => open), stopped);
});

test("F46: cleanup gets every answer, also after an abort", async () => {
  const controller = new AbortController();
  let answers = 0;
  const cleanup = gen(function* () {
    for (let count = 0; count < 3; count += 1) {
      yield* ask(0);
      answers += 1;
    }
  });
  const program = gen(function* () {
    controller.abort("why");
    yield* open;
  });
  const handled = handle(ask, () => idle)(ensuring(cleanup)(program));
  const exit = await runPromiseExit(handled, controller.signal);
  assert.deepEqual(exit, cancelled("why"));
  assert.equal(answers, 3);
});

test("Rule 8: a loop that reaches no checkpoint goes on after an abort", async () => {
  // The two loops that the rule names. If one of them ends early, the rule and
  // this test are out of date.
  for (const step of [() => idle, () => addFinalizer(idle)]) {
    const controller = new AbortController();
    let round = 0;
    const loop = gen(function* () {
      while (round < 1000) {
        round += 1;
        if (round === 3) controller.abort("why");
        yield* step();
      }
    });
    const exit = await runPromiseExit(scoped(loop), controller.signal);
    assert.equal(round, 1000);
    // The end of the scope is a checkpoint.
    assert.deepEqual(exit, cancelled("why"));
  }
});

test("F47: a closing finally goes on after its own handler answers", () => {
  const events = [];
  const cleaning = handle(
    ask,
    () => idle,
  )(
    gen(function* () {
      yield* ask(0);
      events.push("answered");
      yield* ask(0);
    }),
  );
  const closing = gen(function* () {
    try {
      yield* stop;
    } finally {
      yield* cleaning;
      events.push("rest");
    }
  });
  const caller = gen(function* () {
    yield* closing;
    events.push("caller went on");
  });
  assert.deepEqual(runSyncExit(caller), stop);
  assert.deepEqual(events, ["answered", "rest"]);
});

test("F47: a run inside a closing finally still sees its own abort", async () => {
  const controller = new AbortController();
  let round = 0;
  let inner;
  const loop = gen(function* () {
    while (round < 1000) {
      round += 1;
      if (round === 3) controller.abort("why");
      yield* ask(0);
    }
  });
  const closing = gen(function* () {
    try {
      yield* stop;
    } finally {
      // It runs up to its first wait inside this finally.
      inner = runPromiseExit(handle(ask, () => idle)(loop), controller.signal);
    }
  });
  assert.deepEqual(runSyncExit(closing), stop);
  assert.deepEqual(await inner, cancelled("why"));
  assert.equal(round, 3);
});

test("F49: a step that throws a settled error again gives it a new place", () => {
  const settles = program =>
    gen(function* () {
      try {
        yield* program;
      } catch {
        // The cleanup goes on.
      }
    });
  const cleanup = gen(function* () {
    yield* settles(ensuring(idle)(throws(first)));
    yield* settles(ensuring(raises(second))(throws(Error("body"))));
    yield* throws(first);
  });
  const exit = runSyncExit(ensuring(cleanup)(stop));
  assert.deepEqual(exit.errors, [second, first]);
});

test("F50: the error of a clause has its place where a block catches it", () => {
  const refuses = handle(ask, () => raises(first))(ask(0));
  const cleanup = gen(function* () {
    try {
      yield* refuses;
    } finally {
      try {
        yield* ensuring(raises(second))(raises(Error("body")));
      } catch {
        // The error of the clause is still on its way.
      }
    }
  });
  const exit = runSyncExit(ensuring(cleanup)(stop));
  assert.deepEqual(exit.errors, [second, first]);
});

test("F50: a clause that throws in a closing finally skips no code", () => {
  let isOver = false;
  const refuses = handle(ask, () => raises(first))(ask(0));
  const exit = runSyncExit(
    stopThen(
      gen(function* () {
        try {
          yield* refuses;
        } catch {
          isOver = true;
        }
      }),
    ),
  );
  assert.equal(isOver, true);
  assert.deepEqual(exit, stop);
});

/** Stops inside `wrap` with a tag that throws `first`. */
const unreadable = wrap => {
  const bad = fail({
    get _tag() {
      throw first;
    },
  });
  return catchTag("Stop", () => idle)(wrap(bad));
};
/** The same in a scope that runs these releases, the last one first. */
const unreadableAfter = releases =>
  unreadable(bad =>
    scoped(
      gen(function* () {
        for (const release of releases) yield* addFinalizer(release);
        yield* bad;
      }),
    ),
  );

test("F51: a cleanup error gets no place from the error of the closer", () => {
  const listedBy = (...releases) => {
    const exit = runSyncExit(unreadableAfter(releases));
    assert.deepEqual(exit.primary, defect(first));
    return exit.errors;
  };
  assert.deepEqual(listedBy(raises(first), raises(second)), [second, first]);
  // A block in one release ends with a marker of its own.
  const nested = [ensuring(idle)(idle), scoped(idle)];
  for (const block of nested) {
    const errors = listedBy(
      raises(first),
      raises(second),
      block,
      raises(first),
    );
    assert.deepEqual(errors, [first, second, first]);
  }
});

// Rule 2: the exit says if a closing finally ended early. No tag is needed.
test("F53: a cancellation does not hide that a closing finally ended early", async () => {
  const recovers = catchTag("Stop", () => idle);
  for (const [cancels, primary] of [
    [false, done(0)],
    [true, cancelled("why")],
  ]) {
    const controller = new AbortController();
    const step = promise(async () => {
      if (cancels) controller.abort("why");
    });
    const program = recovers(stopThen(recovers(ensuring(step)(stop))));
    const exit = await runPromiseExit(program, controller.signal);
    assert.deepEqual(exit.primary, primary);
    assert.equal(exit.errors.length, 1);
    assert.match(exit.errors[0].message, endedEarly);
  }
});

test("F50: an answer in a cleanup gives no error a place", () => {
  const answered = handle(ask, () => idle)(ask(0));
  const releases = [raises(first), raises(second), answered, raises(first)];
  const exit = runSyncExit(unreadableAfter(releases));
  assert.deepEqual(exit.errors, [first, second, first]);
});

test("F52: the error of a tag is caught after the cleanup that it waits for", () => {
  const failing = program => ensuring(raises(second))(program);
  const inner = unreadable(failing);
  const exit = runSyncExit(ensuring(inner)(stop));
  assert.deepEqual(exit.primary, stop);
  assert.deepEqual(exit.errors, [second, first]);
});
