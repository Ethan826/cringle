// The helpers that the behavior tests of src/result.ts share. The laws are
// checked on every result and every function over three values and two
// errors, and each expected result comes from plain data, never from the
// library's own functions. A result is read with its predicates, never
// through its tag. This file holds no test of its own.
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  fail,
  flatMap,
  fromOption,
  isFailure,
  isSuccess,
  map,
  mapError,
  match,
  succeed,
} from "../src/result.ts";

/** The three values and the two errors. */
export const values = [0, 1, 2];
export const errors = ["a", "b"];

// A plain result is a pair of the word "success" or "failure" and what the
// result holds.
export const plainSuccess = value => ["success", value];
export const plainFailure = error => ["failure", error];
export const isPlainSuccess = ([kind]) => kind === "success";
export const plainResults = [
  ...values.map(plainSuccess),
  ...errors.map(plainFailure),
];
export const fromPlain = plain =>
  isPlainSuccess(plain) ? succeed(plain[1]) : fail(plain[1]);
/** The plain form of a library result, after checking it is one or other. */
export const toPlain = result => {
  assert.notEqual(isSuccess(result), isFailure(result), "neither or both");
  return isSuccess(result)
    ? plainSuccess(result.value)
    : plainFailure(result.error);
};

/** Every table from the inputs to one of the outputs, as a map. */
const tablesFrom = (inputs, outputs) =>
  inputs
    .reduce(
      (tables, _input) =>
        tables.flatMap(table => outputs.map(output => [...table, output])),
      [[]],
    )
    .map(row => new Map(inputs.map((input, index) => [input, row[index]])));
export const valueTables = tablesFrom(values, values);
export const resultTables = tablesFrom(values, plainResults);
export const errorTables = tablesFrom(errors, errors);
export const plainFunction = table => input => table.get(input);
export const resultFunction = table => value => fromPlain(table.get(value));

export const plainMap = (plain, table) =>
  isPlainSuccess(plain) ? plainSuccess(table.get(plain[1])) : plain;
export const plainFlatMap = (plain, table) =>
  isPlainSuccess(plain) ? table.get(plain[1]) : plain;
export const plainMapError = (plain, table) =>
  isPlainSuccess(plain) ? plain : plainFailure(table.get(plain[1]));

/** The two ways to call the five functions that take a callback. */
const styles = {
  direct: combinator => (input, argument) => combinator(input, argument),
  piped: combinator => (input, argument) => combinator(argument)(input),
};
export const combinators = { map, flatMap, mapError, match, fromOption };
/** Adds one test for each style, which gets the five functions in it. */
export const forEachStyle = (name, check) => {
  for (const [style, call] of Object.entries(styles))
    test(`${name} (${style})`, () =>
      check(
        Object.fromEntries(
          Object.entries(combinators).map(([key, each]) => [key, call(each)]),
        ),
      ));
};

export const identity = value => value;
export const compose = (later, first) => value => later(first(value));

/**
 * Checks a law: both sides equal each other, and each equals the result
 * computed from plain data.
 */
export const assertLaw = (left, right, expected) => {
  assert.deepEqual(left, right);
  assert.deepEqual(left, expected);
  assert.deepEqual(right, expected);
};

/** A callback that records the arguments of each call. */
export const recorder = returned => {
  const calls = [];
  const callback = (...args) => {
    calls.push(args);
    return returned;
  };
  return { calls, callback };
};

/** Values that a check of truthiness or of the content would get wrong. */
export const falsy = [undefined, null, Number.NaN, 0, -0, "", false];
