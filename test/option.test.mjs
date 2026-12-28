// map and flatMap of src/option.ts, and their laws. Runs under `bun test` and
// `node --test`, as do option-match.test.mjs and option-values.test.mjs.
import assert from "node:assert/strict";
import { test } from "node:test";
import { flatMap, isSome, map, none, some } from "../src/option.ts";
import {
  compose,
  forEachStyle,
  fromPlain,
  identity,
  optionCount,
  optionFunction,
  optionFunctionCount,
  optionTables,
  plainFlatMap,
  plainMap,
  plainOptions,
  recorder,
  toPlain,
  valueFunction,
  valueFunctionCount,
  valueTables,
  values,
} from "./option-helpers.mjs";

test("the three values give 4 options, 27 and 64 functions", () => {
  assert.equal(plainOptions.length, optionCount);
  assert.equal(valueTables.length, valueFunctionCount);
  assert.equal(optionTables.length, optionFunctionCount);
});

forEachStyle("map and flatMap give the result in the table", call => {
  for (const plain of plainOptions) {
    for (const table of valueTables)
      assert.deepEqual(
        toPlain(call.map(fromPlain(plain), valueFunction(table))),
        plainMap(plain, table),
      );
    for (const table of optionTables)
      assert.deepEqual(
        toPlain(call.flatMap(fromPlain(plain), optionFunction(table))),
        plainFlatMap(plain, table),
      );
  }
});

/**
 * Checks a law: both sides equal each other, and each equals the result
 * computed from the plain table.
 */
const assertLaw = (left, right, expected) => {
  assert.deepEqual(left, right);
  assert.deepEqual(left, expected);
  assert.deepEqual(right, expected);
};

forEachStyle("map keeps identity and composition", call => {
  for (const plain of plainOptions) {
    const option = fromPlain(plain);
    assertLaw(toPlain(call.map(option, identity)), plain, plain);
    for (const laterTable of valueTables)
      for (const firstTable of valueTables) {
        const later = valueFunction(laterTable);
        const first = valueFunction(firstTable);
        assertLaw(
          toPlain(call.map(option, compose(later, first))),
          toPlain(call.map(call.map(option, first), later)),
          plainMap(plainMap(plain, firstTable), laterTable),
        );
      }
  }
});

forEachStyle("flatMap has the identity and associativity laws", call => {
  for (const value of values)
    for (const table of optionTables)
      assertLaw(
        toPlain(call.flatMap(some(value), optionFunction(table))),
        toPlain(optionFunction(table)(value)),
        table[value],
      );
  for (const plain of plainOptions) {
    const option = fromPlain(plain);
    assertLaw(toPlain(call.flatMap(option, some)), plain, plain);
    for (const firstTable of optionTables)
      for (const laterTable of optionTables) {
        const first = optionFunction(firstTable);
        const later = optionFunction(laterTable);
        const both = value => call.flatMap(first(value), later);
        assertLaw(
          toPlain(call.flatMap(call.flatMap(option, first), later)),
          toPlain(call.flatMap(option, both)),
          plainFlatMap(plainFlatMap(plain, firstTable), laterTable),
        );
      }
  }
});

forEachStyle("map is flatMap followed by some, and does not flatten", call => {
  for (const plain of plainOptions)
    for (const table of valueTables) {
      const option = fromPlain(plain);
      const change = valueFunction(table);
      const wrapped = value => some(change(value));
      assertLaw(
        toPlain(call.map(option, change)),
        toPlain(call.flatMap(option, wrapped)),
        plainMap(plain, table),
      );
    }
  const nested = call.map(some(0), none);
  assert.ok(isSome(nested));
  assert.ok(Object.is(nested.value, none()));
});

test("map and flatMap call a callback once, with the value alone", () => {
  for (const combinator of [map, flatMap]) {
    for (const value of values) {
      const direct = recorder(some(value));
      combinator(some(value), direct.callback);
      assert.deepEqual(direct.calls, [[value]]);
      const piped = recorder(some(value));
      const step = combinator(piped.callback);
      assert.deepEqual(piped.calls, []);
      step(some(value));
      assert.deepEqual(piped.calls, [[value]]);
    }
    const absent = recorder(some(0));
    combinator(none(), absent.callback);
    combinator(absent.callback)(none());
    assert.deepEqual(absent.calls, []);
  }
});
