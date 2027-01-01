// The helpers that the behavior tests of src/data/option.ts share. The laws are
// checked on every option and every function over three values, and each
// expected result comes from a plain table, never from the library's own map
// or flatMap. This file holds no test of its own.
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  flatMap,
  isNone,
  isSome,
  map,
  match,
  none,
  some,
} from "../src/data/option.ts";

/** The three values. */
export const values = [0, 1, 2];
export const optionCount = 4;
export const valueFunctionCount = 27;
export const optionFunctionCount = 64;

// A plain option is null when absent, and a one-element array when present.
const plainNone = null;
export const plainOptions = [plainNone, ...values.map(value => [value])];
export const fromPlain = plain =>
  plain === plainNone ? none() : some(plain[0]);
/** The plain form of a library option, after checking it is one or other. */
export const toPlain = option => {
  assert.notEqual(isSome(option), isNone(option), "neither or both cases");
  return isSome(option) ? [option.value] : plainNone;
};

/** Every table from the three values to one of the outputs. */
const tablesTo = outputs =>
  values.reduce(
    (tables, _value) =>
      tables.flatMap(table => outputs.map(output => [...table, output])),
    [[]],
  );
export const valueTables = tablesTo(values);
export const optionTables = tablesTo(plainOptions);
export const valueFunction = table => value => table[value];
export const optionFunction = table => value => fromPlain(table[value]);

export const plainMap = (plain, table) =>
  plain === plainNone ? plainNone : [table[plain[0]]];
export const plainFlatMap = (plain, table) =>
  plain === plainNone ? plainNone : table[plain[0]];

/**
 * `map`, `flatMap` and `match` called with the option first, for the laws.
 * Each makes the step from its callback, then gives the step the option,
 * which is the one way to call them.
 */
const call = combinator => (option, argument) => combinator(argument)(option);
/** Adds a test that gets `map`, `flatMap` and `match` in that form. */
export const testSteps = (name, check) =>
  test(name, () =>
    check({ map: call(map), flatMap: call(flatMap), match: call(match) }),
  );

export const identity = value => value;
export const compose = (later, first) => value => later(first(value));

/** A callback that records the arguments of each call. */
export const recorder = result => {
  const calls = [];
  const callback = (...args) => {
    calls.push(args);
    return result;
  };
  return { calls, callback };
};
