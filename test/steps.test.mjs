// The eight functions that take a callback and return a step: map, flatMap and
// match of src/data/option.ts and src/data/result.ts, mapError and fromOption.
// How a step is made, and what it does with a subject or a callback that the
// types would refuse. The tables are in test/steps-helpers.mjs. Runs under `bun
// test` and `node --test`.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as O from "../src/data/option.ts";
import * as R from "../src/data/result.ts";
import {
  functions,
  handWritten,
  handWrittenOutcomes,
  isNamedTypeError,
  notFunctions,
  otherReturned,
  sameCalls,
  sameOutcome,
  wrongSubjects,
} from "./steps-helpers.mjs";

/** A callback that records its calls and returns what the case needs. */
const recording = ({ returns }) => {
  const calls = [];
  const callback = (...args) => {
    calls.push(args);
    return returns;
  };
  return { calls, callback };
};

test("each makes a step from its callback and calls nothing", () => {
  for (const each of functions) {
    const { calls, callback } = recording(each);
    const step = each.make(callback);
    assert.equal(typeof step, "function", each.label);
    assert.deepEqual(calls, [], each.label);
    step(each.applies);
    assert.equal(calls.length, 1, each.label);
    step(each.skips);
    assert.equal(calls.length, 1, `${each.label}, the other case`);
  }
});

test("making a match step reads neither case", () => {
  const unread = {
    get onNone() {
      throw new Error("read onNone");
    },
    get onSome() {
      throw new Error("read onSome");
    },
    get onFailure() {
      throw new Error("read onFailure");
    },
    get onSuccess() {
      throw new Error("read onSuccess");
    },
  };
  assert.equal(typeof O.match(unread), "function");
  assert.equal(typeof R.match(unread), "function");
});

test("more arguments change nothing, as from Array.from", () => {
  for (const each of functions) {
    const { returns } = handWrittenOutcomes[each.label];
    const makers = {
      ordinary: argument => each.raw(argument),
      "Array.from": argument => Array.from([argument], each.raw)[0],
      "four arguments": argument => each.raw(argument, 0, [argument], "more"),
    };
    for (const subject of [each.applies, each.skips]) {
      const outcomes = Object.entries(makers).map(([way, make]) => {
        const { calls, callback } = recording({ returns });
        const other = recording({ returns: otherReturned });
        const step = make(each.argument(callback, other.callback));
        assert.equal(typeof step, "function", `${each.label}, ${way}`);
        return { way, got: step(subject), calls: [calls, other.calls] };
      });
      const [ordinary, ...others] = outcomes;
      for (const { way, got, calls } of others) {
        const label = `${each.label}, ${way}, ${subject._tag}`;
        assert.ok(sameOutcome(got, ordinary.got), label);
        assert.ok(sameCalls(calls, ordinary.calls), label);
      }
    }
  }
});

test("a wrong subject throws a TypeError, and no callback runs", () => {
  for (const each of functions)
    for (const subject of wrongSubjects(each)) {
      const { calls, callback } = recording(each);
      const other = recording(each);
      const step = each.make(callback, other.callback);
      assert.throws(
        () => step(subject),
        isNamedTypeError(each.name),
        `${each.label} with ${String(subject)}`,
      );
      assert.deepEqual(calls, [], each.label);
      assert.deepEqual(other.calls, [], `${each.label}, the other case`);
    }
});

test("control: a plain object written by hand works, for each case", () => {
  for (const each of functions) {
    const [applies, skips] = handWritten(each);
    const outcome = handWrittenOutcomes[each.label];
    const { calls, callback } = recording(outcome);
    const other = recording({ returns: otherReturned });
    const step = each.make(callback, other.callback);
    const first = `${each.label}, case that applies`;
    assert.ok(outcome.applies(applies)(step(applies)), first);
    assert.equal(calls.length, 1, first);
    assert.deepEqual(other.calls, [], first);
    const second = `${each.label}, other case`;
    assert.ok(outcome.skips(skips)(step(skips)), second);
    assert.equal(calls.length, 1, second);
    const otherArguments = skips._tag === "Failure" ? [skips.error] : [];
    if (each.name === "match") {
      assert.deepEqual(other.calls, [otherArguments], second);
      assert.ok(Object.is(other.calls[0][0], otherArguments[0]), second);
    }
  }
});

test("a callback that is not a function throws when the step is made", () => {
  for (const each of functions.filter(({ name }) => name !== "match"))
    for (const callback of notFunctions)
      assert.throws(
        () => each.raw(callback),
        isNamedTypeError(each.name),
        `${each.label} with ${String(callback)}`,
      );
});

test("match refuses undefined and null cases when the step is made", () => {
  for (const match of [O.match, R.match])
    for (const cases of [undefined, null])
      assert.throws(() => match(cases), isNamedTypeError("match"));
});

test("match reads only the case that fits, and checks only that one", () => {
  const rows = [
    [O.match, O.some(1), "onSome", "onNone"],
    [O.match, O.none(), "onNone", "onSome"],
    [R.match, R.succeed(1), "onSuccess", "onFailure"],
    [R.match, R.fail("a"), "onFailure", "onSuccess"],
  ];
  for (const [match, subject, fits, other] of rows) {
    for (const wrong of notFunctions) {
      const cases = {
        [fits]: wrong,
        get [other]() {
          throw new Error(`read ${other}`);
        },
      };
      const step = match(cases);
      assert.throws(
        () => step(subject),
        error =>
          error instanceof TypeError
          && error.message.startsWith("match needs")
          && error.message.includes(fits),
        `${fits} is ${String(wrong)}`,
      );
    }
    const cases = {
      [fits]() {
        return this;
      },
      get [other]() {
        throw new Error(`read ${other}`);
      },
    };
    assert.ok(Object.is(match(cases)(subject), cases), `this in ${fits}`);
  }
});

test("match calls a case as a method, not through its call or apply", () => {
  const rows = [
    [O.match, O.some(1), "onSome"],
    [O.match, O.none(), "onNone"],
    [R.match, R.succeed(1), "onSuccess"],
    [R.match, R.fail("a"), "onFailure"],
  ];
  for (const [match, subject, fits] of rows) {
    const own = function () {
      return this;
    };
    const cases = {
      [fits]: Object.assign(own, { call: undefined, apply: undefined }),
    };
    assert.ok(Object.is(match(cases)(subject), cases), fits);
  }
});

test("match called the old way from untyped code throws when it runs", () => {
  const optionStep = O.match(O.some(1), { onNone: () => 0 });
  assert.throws(() => optionStep(O.none()), isNamedTypeError("match"));
  const resultStep = R.match(R.succeed(1), { onFailure: () => 0 });
  assert.throws(() => resultStep(R.fail("a")), isNamedTypeError("match"));
});

test("each callback gets the very object inside, and nothing more", () => {
  for (const each of functions) {
    const { calls, callback } = recording(each);
    each.make(callback)(each.applies);
    assert.equal(calls.length, 1, each.label);
    assert.equal(calls[0].length, each.inside.length, each.label);
    for (const [index, inside] of each.inside.entries())
      assert.ok(Object.is(calls[0][index], inside), each.label);
  }
});
