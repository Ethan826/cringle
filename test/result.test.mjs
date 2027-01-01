// The behavior of the constructors, the predicates and match in
// src/data/result.ts, and of what every result shares: freezing, no iterator
// and the names the module exports. The helpers are in test/result-helpers.mjs.
// Runs under `bun test` and `node --test`.
import assert from "node:assert/strict";
import { test } from "node:test";
import { none } from "../src/data/option.ts";
import * as Module from "../src/data/result.ts";
import {
  fail,
  isFailure,
  isSuccess,
  match,
  succeed,
} from "../src/data/result.ts";
import {
  errors,
  falsy,
  testSteps,
  fromPlain,
  plainResults,
  recorder,
  values,
} from "./result-helpers.mjs";

/** Cases for `match` that record their calls. */
const matchRecorders = () => {
  const onFailure = recorder("failure");
  const onSuccess = recorder("success");
  return {
    onFailure,
    onSuccess,
    cases: { onFailure: onFailure.callback, onSuccess: onSuccess.callback },
  };
};

testSteps("match calls only the case that applies", call => {
  for (const value of values) {
    const { onFailure, onSuccess, cases } = matchRecorders();
    assert.equal(call.match(succeed(value), cases), "success");
    assert.deepEqual(onSuccess.calls, [[value]]);
    assert.deepEqual(onFailure.calls, []);
  }
  for (const error of errors) {
    const { onFailure, onSuccess, cases } = matchRecorders();
    assert.equal(call.match(fail(error), cases), "failure");
    assert.deepEqual(onFailure.calls, [[error]]);
    assert.deepEqual(onSuccess.calls, []);
  }
});

test("making a match step calls neither case", () => {
  const { onFailure, onSuccess, cases } = matchRecorders();
  match(cases);
  assert.deepEqual([onFailure.calls, onSuccess.calls], [[], []]);
});

/** Cases for `match` whose getters count each read. */
const countedCases = () => {
  const reads = { onFailure: 0, onSuccess: 0 };
  const cases = {
    get onFailure() {
      reads.onFailure += 1;
      return () => "failure";
    },
    get onSuccess() {
      reads.onSuccess += 1;
      return () => "success";
    },
  };
  return { reads, cases };
};

// The case that applies is read twice: once for the check that it is a
// function, and once to call it as a method of the cases.
test("match reads only the case that applies, twice", () => {
  const inputs = [
    [succeed(0), { onFailure: 0, onSuccess: 2 }],
    [fail("a"), { onFailure: 2, onSuccess: 0 }],
  ];
  for (const [result, expected] of inputs) {
    const piped = countedCases();
    const step = match(piped.cases);
    assert.deepEqual(piped.reads, { onFailure: 0, onSuccess: 0 });
    step(result);
    assert.deepEqual(piped.reads, expected);
  }
});

testSteps("match returns the result of the case unchanged", call => {
  for (const returned of [undefined, { inner: 0 }]) {
    const cases = { onFailure: () => returned, onSuccess: () => returned };
    assert.ok(Object.is(call.match(fail("a"), cases), returned));
    assert.ok(Object.is(call.match(succeed(0), cases), returned));
  }
});

const aFunction = () => 0;

test("isSuccess and isFailure tell the two forms apart", () => {
  const contents = [...falsy, 1, "a", aFunction, succeed(0), fail("a")];
  for (const content of contents) {
    assert.equal(isSuccess(succeed(content)), true);
    assert.equal(isFailure(succeed(content)), false);
    assert.equal(isSuccess(fail(content)), false);
    assert.equal(isFailure(fail(content)), true);
  }
});

test("succeed and fail keep their content, compared with Object.is", () => {
  const contents = [
    ...falsy,
    aFunction,
    new Error("content"),
    none(),
    succeed(0),
    fail("a"),
  ];
  for (const content of contents) {
    const success = succeed(content);
    assert.ok(isSuccess(success));
    assert.ok(Object.is(success.value, content));
    const failure = fail(content);
    assert.ok(isFailure(failure));
    assert.ok(Object.is(failure.error, content));
  }
});

test("premise: a write to a frozen object throws in a module", () => {
  const frozen = Object.freeze({ field: 0 });
  assert.throws(() => {
    frozen.field = 1;
  }, TypeError);
  // Control. The same write to an object that is not frozen succeeds.
  const open = { field: 0 };
  open.field = 1;
  assert.equal(open.field, 1);
});

test("results are frozen one level deep", () => {
  const inner = { field: 0 };
  const success = succeed(inner);
  const failure = fail(inner);
  assert.throws(() => {
    success.value = 1;
  }, TypeError);
  assert.throws(() => {
    failure.error = 1;
  }, TypeError);
  for (const each of [success, failure])
    assert.throws(() => {
      each.added = 1;
    }, TypeError);
  assert.doesNotThrow(() => {
    inner.field = 1;
  });
  assert.equal(success.value.field, 1);
  assert.equal(failure.error.field, 1);
});

test("no result is iterable", () => {
  const results = [...plainResults.map(fromPlain), succeed(fail("a"))];
  for (const result of results) assert.equal(Symbol.iterator in result, false);
});

test("the module exports exactly the nine functions", () => {
  assert.deepEqual(Object.keys(Module).sort(), [
    "fail",
    "flatMap",
    "fromOption",
    "isFailure",
    "isSuccess",
    "map",
    "mapError",
    "match",
    "succeed",
  ]);
});
