// The behavior of mapError and fromOption in src/data/result.ts, and the
// callbacks and thrown errors of all five functions that take a callback.
// Each expected result comes from plain data. The helpers are in
// test/result-helpers.mjs. Runs under `bun test` and `node --test`.
import assert from "node:assert/strict";
import { test } from "node:test";
import { none, some } from "../src/data/option.ts";
import {
  fail,
  isFailure,
  isSuccess,
  mapError,
  succeed,
} from "../src/data/result.ts";
import {
  assertLaw,
  combinators,
  compose,
  errorTables,
  falsy,
  testSteps,
  fromPlain,
  identity,
  plainFunction,
  plainMapError,
  plainResults,
  recorder,
  toPlain,
} from "./result-helpers.mjs";

testSteps("mapError gives the table, identity and composition", call => {
  for (const plain of plainResults) {
    const result = fromPlain(plain);
    for (const table of errorTables)
      assert.deepEqual(
        toPlain(call.mapError(result, plainFunction(table))),
        plainMapError(plain, table),
      );
    assertLaw(toPlain(call.mapError(result, identity)), plain, plain);
    for (const laterTable of errorTables)
      for (const firstTable of errorTables) {
        const later = plainFunction(laterTable);
        const first = plainFunction(firstTable);
        assertLaw(
          toPlain(call.mapError(result, compose(later, first))),
          toPlain(call.mapError(call.mapError(result, first), later)),
          plainMapError(plainMapError(plain, firstTable), laterTable),
        );
      }
  }
});

/**
 * For each function with a callback: the input on which the callback
 * applies, the arguments it must get there, and an input on which it must
 * not run.
 */
const branches = {
  map: { applies: succeed(1), args: [1], skips: fail("a") },
  flatMap: { applies: succeed(1), args: [1], skips: fail("a") },
  mapError: { applies: fail("a"), args: ["a"], skips: succeed(1) },
  fromOption: { applies: none(), args: [], skips: some(1) },
};

test("each callback runs once with its arguments, where it applies", () => {
  for (const [name, { applies, args, skips }] of Object.entries(branches)) {
    const combinator = combinators[name];
    const piped = recorder(succeed(0));
    const step = combinator(piped.callback);
    assert.deepEqual(piped.calls, [], `${name} piped, made`);
    step(applies);
    assert.deepEqual(piped.calls, [args], `${name} piped`);
    step(skips);
    assert.deepEqual(piped.calls, [args], `${name} piped, other branch`);
  }
});

testSteps("fromOption fails only for none, with what onNone returns", call => {
  const object = { inner: 0 };
  for (const value of [...falsy, object]) {
    const result = call.fromOption(some(value), () => "missing");
    assert.ok(isSuccess(result));
    assert.ok(Object.is(result.value, value));
  }
  const reason = { missing: true };
  const result = call.fromOption(none(), () => reason);
  assert.ok(isFailure(result));
  assert.ok(Object.is(result.error, reason));
});

test("mapError holds the very object that change returns", () => {
  const reason = { _tag: "Invalid", issues: ["negative"] };
  const result = mapError(() => reason)(fail("a"));
  assert.ok(isFailure(result));
  assert.ok(Object.is(result.error, reason));
  assert.ok(Object.is(result.error.issues, reason.issues));
});

test("premise: a thrown object is caught as the same object", () => {
  const error = new Error("thrown");
  assert.throws(
    () => {
      throw error;
    },
    thrown => Object.is(thrown, error),
  );
  // Control. An equal object is not the same object.
  const twin = new Error("thrown");
  assert.deepEqual(twin, error);
  assert.throws(
    () => {
      throw twin;
    },
    thrown => !Object.is(thrown, error),
  );
});

testSteps("an error from a callback arrives as the same object", call => {
  const error = new Error("thrown by a callback");
  const raise = () => {
    throw error;
  };
  const isSame = thrown => Object.is(thrown, error);
  assert.throws(() => call.map(succeed(0), raise), isSame);
  assert.throws(() => call.flatMap(succeed(0), raise), isSame);
  assert.throws(() => call.mapError(fail("a"), raise), isSame);
  assert.throws(() => call.fromOption(none(), raise), isSame);
  const cases = { onFailure: raise, onSuccess: raise };
  assert.throws(() => call.match(fail("a"), cases), isSame);
  assert.throws(() => call.match(succeed(0), cases), isSame);
});
