// The behavior of map and flatMap in src/result.ts, checked on every result
// and every function over three values and two errors. Each expected result
// comes from plain data. The helpers are in test/result-helpers.mjs. Runs
// under `bun test` and `node --test`.
import assert from "node:assert/strict";
import { test } from "node:test";
import { fail, isSuccess, succeed } from "../src/result.ts";
import {
  assertLaw,
  compose,
  errorTables,
  errors,
  forEachStyle,
  fromPlain,
  identity,
  isPlainSuccess,
  plainFailure,
  plainFlatMap,
  plainFunction,
  plainMap,
  plainResults,
  recorder,
  resultFunction,
  resultTables,
  toPlain,
  valueTables,
  values,
} from "./result-helpers.mjs";

const resultCount = 5;
const valueFunctionCount = 27;
const resultFunctionCount = 125;
const errorFunctionCount = 4;

test("the values and errors give 5 results, 27, 125 and 4 functions", () => {
  assert.equal(plainResults.length, resultCount);
  assert.equal(valueTables.length, valueFunctionCount);
  assert.equal(resultTables.length, resultFunctionCount);
  assert.equal(errorTables.length, errorFunctionCount);
});

forEachStyle("map and flatMap give the result in the table", call => {
  for (const plain of plainResults) {
    for (const table of valueTables)
      assert.deepEqual(
        toPlain(call.map(fromPlain(plain), plainFunction(table))),
        plainMap(plain, table),
      );
    for (const table of resultTables)
      assert.deepEqual(
        toPlain(call.flatMap(fromPlain(plain), resultFunction(table))),
        plainFlatMap(plain, table),
      );
  }
});

forEachStyle("map keeps identity and composition", call => {
  for (const plain of plainResults) {
    const result = fromPlain(plain);
    assertLaw(toPlain(call.map(result, identity)), plain, plain);
    for (const laterTable of valueTables)
      for (const firstTable of valueTables) {
        const later = plainFunction(laterTable);
        const first = plainFunction(firstTable);
        assertLaw(
          toPlain(call.map(result, compose(later, first))),
          toPlain(call.map(call.map(result, first), later)),
          plainMap(plainMap(plain, firstTable), laterTable),
        );
      }
  }
});

forEachStyle("flatMap has the identity and associativity laws", call => {
  for (const value of values)
    for (const table of resultTables)
      assertLaw(
        toPlain(call.flatMap(succeed(value), resultFunction(table))),
        toPlain(resultFunction(table)(value)),
        table.get(value),
      );
  for (const plain of plainResults) {
    const result = fromPlain(plain);
    assertLaw(toPlain(call.flatMap(result, succeed)), plain, plain);
    for (const firstTable of resultTables)
      for (const laterTable of resultTables) {
        const first = resultFunction(firstTable);
        const later = resultFunction(laterTable);
        const both = value => call.flatMap(first(value), later);
        assertLaw(
          toPlain(call.flatMap(call.flatMap(result, first), later)),
          toPlain(call.flatMap(result, both)),
          plainFlatMap(plainFlatMap(plain, firstTable), laterTable),
        );
      }
  }
});

forEachStyle(
  "map is flatMap followed by succeed, and does not flatten",
  call => {
    for (const plain of plainResults)
      for (const table of valueTables) {
        const result = fromPlain(plain);
        const change = plainFunction(table);
        const wrapped = value => succeed(change(value));
        assertLaw(
          toPlain(call.map(result, change)),
          toPlain(call.flatMap(result, wrapped)),
          plainMap(plain, table),
        );
      }
    const inner = fail("a");
    const nested = call.map(succeed(0), () => inner);
    assert.ok(isSuccess(nested));
    assert.ok(Object.is(nested.value, inner));
  },
);

forEachStyle("the first failure wins, and next is not called", call => {
  for (const error of errors) {
    const next = recorder(succeed(0));
    assert.deepEqual(
      toPlain(call.flatMap(fail(error), next.callback)),
      plainFailure(error),
    );
    assert.deepEqual(next.calls, []);
  }
});

forEachStyle(
  "the case that a function leaves alone is the same object",
  call => {
    for (const plain of plainResults) {
      const result = fromPlain(plain);
      const kept = isPlainSuccess(plain)
        ? [call.mapError(result, identity)]
        : [call.map(result, identity), call.flatMap(result, succeed)];
      for (const each of kept) assert.ok(Object.is(each, result));
    }
  },
);
