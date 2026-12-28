// After a stop or a cancellation, the code after a helper must never run.
// Every program here has such code. Finding F1 in docs/findings.md.
import assert from "node:assert/strict";
import * as A from "./async.ts";
import * as P from "./program.ts";
import * as R from "./result.ts";
import { handle, operation } from "./handler.ts";
import { pipe } from "./pipe.ts";

const events = [];
const check = (...expected) => assert.deepEqual(events.splice(0), expected);
const makeOperation = operation();
const log = makeOperation(Symbol("log"), "log");
const idle = makeOperation(Symbol("idle"), "idle");
const note = line => {
  events.push(line);
};
const logged = handle(log, line => P.succeed(note(line)));
const unrelated = handle(idle, () => assert.fail("idle was never asked"));
const arrangements = {
  direct: logged,
  "unrelated inside": program => pipe(program, unrelated, logged),
  "unrelated outside": program => pipe(program, logged, unrelated),
};

const stop = R.fail("stop");
const inFinally = body =>
  P.gen(function* () {
    try {
      return yield* body;
    } finally {
      yield* log("asked");
      note("after asked");
    }
  });
const caller = helper =>
  P.gen(function* () {
    try {
      const value = yield* helper;
      note("caller");
      yield* log("caller asked");
      return value;
    } finally {
      note("caller closed");
    }
  });
const isViolation = error => /during cleanup/i.test(error.message);

for (const [name, handler] of Object.entries(arrangements)) {
  // A normal exit may make requests in a plain finally.
  const normal = pipe(P.succeed(1), inFinally, caller, handler);
  assert.deepEqual(P.run(normal), { _tag: "Done", value: 1 }, name);
  check("asked", "after asked", "caller", "caller asked", "caller closed");

  // On a stop the request is refused, and closing still completes.
  const stopped = pipe(stop, inFinally, caller, handler);
  assert.throws(() => P.run(stopped), isViolation, name);
  check("caller closed");
  const exit = await A.run(stopped);
  assert.equal(exit._tag, "CleanupFailed", name);
  assert.equal(exit.primary, stop, name);
  assert.deepEqual(exit.errors.map(isViolation), [true], name);
  check("caller closed");

  // Cancellation closes in the same way.
  const controller = new AbortController();
  const cancelling = P.gen(function* () {
    controller.abort("cancel");
    yield* A.wait(async () => note("late wait"));
  });
  const cancelled = pipe(cancelling, inFinally, caller, handler);
  const outcome = await A.run(cancelled, controller.signal);
  assert.deepEqual(
    outcome.primary,
    { _tag: "Cancelled", reason: "cancel" },
    name,
  );
  check("caller closed");

  // Later cleanup that is allowed does not hide the refusal.
  const inner = pipe(stop, inFinally, A.ensuring(log("outer")));
  const mixed = await A.run(pipe(inner, caller, handler));
  assert.equal(mixed.primary, stop, name);
  assert.deepEqual(mixed.errors.map(isViolation), [true], name);
  check("outer", "caller closed");

  // ensuring may make requests, and its caller stays closed.
  const twice = P.gen(function* () {
    yield* log("first");
    yield* log("second");
    note("cleaned");
  });
  const ensured = pipe(stop, A.ensuring(twice), caller, handler);
  assert.equal(await A.run(ensured), stop, name);
  check("first", "second", "cleaned", "caller closed");
}
console.log("No caller resumes after a stop or a cancellation");
