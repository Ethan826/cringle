// Stops whose tag throws or changes when it is read. Reading it runs code of the
// caller. See findings F51 to F57 in docs/findings.md.
import assert from "node:assert/strict";
import { test } from "node:test";
import { fail } from "../do/result.ts";
import { addFinalizer, promise, scoped } from "./effects.ts";
import { cleanupFailed, defect } from "./exit.ts";
import { ensuring } from "./exits.ts";
import { gen, succeed } from "./program.ts";
import { catchTag } from "./recover.ts";
import { runPromiseExit, runSyncExit } from "./run.ts";

const outer = Error("outer");
const inner = Error("inner");
const close = Error("close");
const idle = succeed(0);
const stop = fail({ _tag: "Stop" });
const raises = error =>
  gen(function* () {
    throw error;
  });
/** A stop whose tag gives these answers in turn, and then the last one again. */
const answering = (...reads) => {
  const left = [...reads];
  return fail({
    get _tag() {
      return (left.length > 1 ? left.shift() : left[0])();
    },
  });
};
const throwing = error => () => {
  throw error;
};
const unreadable = error => answering(throwing(error));
const recovers = catchTag("Selected", () => idle);
const messages = exit => exit.errors?.map(error => error.message) ?? [];

/** Runs a program that gets a step, and cancels in that step if asked to. */
const runWith = (program, cancels) => {
  const controller = new AbortController();
  const step = promise(async () => {
    if (cancels) controller.abort(Error("canceled"));
  });
  return runPromiseExit(program(step), controller.signal);
};

for (const cancels of [false, true]) {
  const when = cancels ? "with a cancellation" : "without a cancellation";

  // Rule 9: the error of reading a tag is thrown after cleanup, and ends the run.
  test(`the error of a tag is the defect, ${when}`, async () => {
    const program = step => recovers(ensuring(step)(unreadable(outer)));
    assert.deepEqual(await runWith(program, cancels), defect(outer));
  });

  test(`the defect keeps the error of its cleanup, ${when}`, async () => {
    const cleanup = step =>
      gen(function* () {
        yield* step;
        throw close;
      });
    const program = step =>
      recovers(ensuring(cleanup(step))(unreadable(outer)));
    const expected = cleanupFailed(defect(outer), [close]);
    assert.deepEqual(await runWith(program, cancels), expected);
  });

  // Rules 5 and 9: the first error is the defect, and the exit lists the second.
  test(`F53: two tags throw, and no error is lost, ${when}`, async () => {
    const program = step =>
      recovers(
        gen(function* () {
          try {
            yield* unreadable(outer);
          } finally {
            yield* recovers(ensuring(step)(unreadable(inner)));
          }
        }),
      );
    const exit = await runWith(program, cancels);
    assert.deepEqual(exit.primary, defect(outer));
    const [found, early, ...rest] = messages(exit);
    assert.equal(found, "inner");
    assert.match(early, /finally ended early/);
    assert.deepEqual(rest, []);
  });
}

// Rule 5: errors are listed in the order in which the library catches them.
test("F54: the error of a tag gets a new place if it was caught before", () => {
  const catches = body =>
    gen(function* () {
      try {
        yield* body;
      } catch {
        // The cleanup goes on.
      }
    });
  const last = recovers(ensuring(raises(close))(unreadable(outer)));
  const blocks = [ensuring(idle)(raises(outer)), recovers(unreadable(outer))];
  for (const block of blocks) {
    const cleanup = gen(function* () {
      yield* catches(block);
      yield* last;
    });
    const exit = runSyncExit(ensuring(cleanup)(stop));
    assert.deepEqual(messages(exit), ["close", "outer"]);
  }
});

// Rule 5: an error that is thrown twice has no promised place, and it is still
// listed. Here its first throw is on its way while the second is caught.
test("F57: an error is listed if the same value is thrown and caught meanwhile", () => {
  const cleanup = gen(function* () {
    try {
      yield* recovers(unreadable(outer));
    } finally {
      try {
        yield* recovers(ensuring(raises(close))(unreadable(outer)));
      } catch {
        // Only the second throw ends here.
      }
    }
  });
  const exit = runSyncExit(ensuring(cleanup)(stop));
  assert.deepEqual(messages(exit).sort(), ["close", "outer"]);
});

// Rule 5: errors are listed in the order in which the library catches them. An
// error that is thrown twice moves no other error.
test("F57: different errors keep their order beside one that is thrown twice", () => {
  const settles = error =>
    gen(function* () {
      try {
        yield* ensuring(idle)(raises(error));
      } catch {
        // The release goes on.
      }
    });
  const program = scoped(
    gen(function* () {
      const releases = [settles(outer), raises(close), raises(inner)];
      for (const release of releases.toReversed()) yield* addFinalizer(release);
      yield* stop;
    }),
  );
  assert.deepEqual(messages(runSyncExit(program)), ["close", "inner"]);
});

for (const [second, read, message] of [
  ["throws", throwing(outer), /^outer$/],
  ["matches", () => "Selected", /tag of a stop changed/],
])
  // Rule 9: either way an error is thrown after cleanup, so no catch in the
  // program sees it.
  test(`F55: no catch sees that a tag ${second} when it is read again`, () => {
    const changes = answering(() => "Other", read);
    const caught = [];
    const program = gen(function* () {
      try {
        yield* changes;
      } catch (error) {
        caught.push(error);
      }
    });
    const exit = runSyncExit(recovers(program));
    assert.deepEqual(caught, []);
    assert.equal(exit._tag, "Defect");
    assert.match(exit.error.message, message);
  });
