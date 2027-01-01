// A function with a direct form and a one-argument form, called with any other
// number of arguments. A function such as reduce passes four, so a function
// given to it by name must stop with an error and not return a step. The
// types refuse most of these calls. test/option-by-name.types.test.mjs and
// test/result-by-name.types.test.mjs show that.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as option from "../src/option.ts";
import * as result from "../src/result.ts";

const { none, some } = option;
const { fail, succeed } = result;

/** A callback that must never run. */
const neverRuns = () => {
  throw new Error("a callback ran");
};
const optionCases = { onNone: neverRuns, onSome: neverRuns };
const resultCases = { onFailure: neverRuns, onSuccess: neverRuns };

/**
 * Each function with two forms: a subject on which the callback would run,
 * the callback, and the direct call that the message must show.
 */
const functions = [
  [option.match, some(1), optionCases, "match(option, cases)"],
  [option.map, some(1), neverRuns, "map(option, change)"],
  [option.flatMap, some(1), neverRuns, "flatMap(option, next)"],
  [result.match, succeed(1), resultCases, "match(result, cases)"],
  [result.map, succeed(1), neverRuns, "map(result, change)"],
  [result.flatMap, succeed(1), neverRuns, "flatMap(result, next)"],
  [result.mapError, fail("a"), neverRuns, "mapError(result, change)"],
  [result.fromOption, none(), neverRuns, "fromOption(option, onNone)"],
];

/** Lists of arguments whose number is neither one nor two. */
const wrongLists = (subject, callback) => [
  [],
  [subject, callback, undefined],
  [callback, 0, [callback]],
  [subject, callback, 0, [callback]],
];

test("any count but one and two throws and shows the direct call", () => {
  for (const [combinator, subject, callback, directCall] of functions)
    for (const list of wrongLists(subject, callback))
      assert.throws(
        () => combinator(...list),
        error =>
          error instanceof TypeError
          && error.message.includes(`${list.length} arguments`)
          && error.message.includes(directCall),
        `${directCall} with ${list.length} arguments`,
      );
});

test("control: one argument makes a step, and two run the callback", () => {
  for (const [combinator, subject, callback, directCall] of functions) {
    assert.equal(typeof combinator(callback), "function", directCall);
    assert.throws(() => combinator(subject, callback), /a callback ran/);
  }
});

test("reduce by name throws, and a function around it works", () => {
  const steps = [n => n + 1, n => n * 2];
  assert.throws(() => steps.reduce(option.map, some(1)), TypeError);
  assert.throws(() => steps.reduce(result.map, succeed(1)), TypeError);
  assert.deepEqual(
    steps.reduce((before, step) => option.map(before, step), some(1)),
    some(4),
  );
  assert.deepEqual(
    steps.reduce((before, step) => result.map(before, step), succeed(1)),
    succeed(4),
  );
});
