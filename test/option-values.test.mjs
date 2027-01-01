// The constructors and predicates of src/data/option.ts, the values that they
// make and what the module exports.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as Module from "../src/data/option.ts";
import {
  fromNullishOr,
  isNone,
  isSome,
  none,
  some,
} from "../src/data/option.ts";
import { values } from "./option-helpers.mjs";

test("isNone and isSome tell the two forms apart", () => {
  assert.equal(isNone(none()), true);
  assert.equal(isSome(none()), false);
  assert.equal(isNone(some(0)), false);
  assert.equal(isSome(some(0)), true);
});

/** Values that a check of truthiness or of the value would get wrong. */
const falsy = [Number.NaN, 0, "", false];
const aFunction = () => 0;

test("some keeps any value, compared with Object.is", () => {
  for (const value of [undefined, null, ...falsy, aFunction, none()]) {
    const option = some(value);
    assert.ok(isSome(option));
    assert.ok(Object.is(option.value, value));
  }
});

test("fromNullishOr is absent for null and undefined only", () => {
  assert.ok(isNone(fromNullishOr(null)));
  assert.ok(isNone(fromNullishOr(undefined)));
  for (const value of [...falsy, { inner: 0 }]) {
    const option = fromNullishOr(value);
    assert.ok(isSome(option));
    assert.ok(Object.is(option.value, value));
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

test("options are frozen one level deep", () => {
  const inner = { field: 0 };
  const option = some(inner);
  assert.throws(() => {
    option.value = 1;
  }, TypeError);
  for (const each of [none(), option])
    assert.throws(() => {
      each.added = 1;
    }, TypeError);
  assert.doesNotThrow(() => {
    inner.field = 1;
  });
  assert.equal(option.value.field, 1);
});

test("none is shared, and no option is iterable", () => {
  assert.ok(Object.is(none(), none()));
  for (const option of [none(), ...values.map(some), some(none())])
    assert.equal(Symbol.iterator in option, false);
});

test("the module exports exactly the eight functions", () => {
  assert.deepEqual(Object.keys(Module).sort(), [
    "flatMap",
    "fromNullishOr",
    "isNone",
    "isSome",
    "map",
    "match",
    "none",
    "some",
  ]);
});
