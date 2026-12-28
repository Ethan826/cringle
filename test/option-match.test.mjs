// match of src/option.ts.
import assert from "node:assert/strict";
import { test } from "node:test";
import { match, none, some } from "../src/option.ts";
import { forEachStyle, recorder, values } from "./option-helpers.mjs";

forEachStyle("match calls only the case that applies", call => {
  for (const value of values) {
    const onNone = recorder("none");
    const onSome = recorder("some");
    const cases = { onNone: onNone.callback, onSome: onSome.callback };
    assert.equal(call.match(some(value), cases), "some");
    assert.deepEqual(onSome.calls, [[value]]);
    assert.deepEqual(onNone.calls, []);
  }
  const onNone = recorder("none");
  const onSome = recorder("some");
  const cases = { onNone: onNone.callback, onSome: onSome.callback };
  assert.equal(call.match(none(), cases), "none");
  assert.deepEqual(onNone.calls, [[]]);
  assert.deepEqual(onSome.calls, []);
});

/** An error raised by reading a case that does not apply. */
const readTooMuch = new Error("read a case that does not apply");

forEachStyle("match reads only the case that applies", call => {
  const someCases = {
    get onNone() {
      throw readTooMuch;
    },
    onSome: value => value,
  };
  const noneCases = {
    onNone: () => "none",
    get onSome() {
      throw readTooMuch;
    },
  };
  for (const value of values)
    assert.equal(call.match(some(value), someCases), value);
  assert.equal(call.match(none(), noneCases), "none");
});

test("making the one-argument match reads neither case", () => {
  const cases = {
    get onNone() {
      throw readTooMuch;
    },
    get onSome() {
      throw readTooMuch;
    },
  };
  assert.doesNotThrow(() => match(cases));
});

forEachStyle("match returns the result unchanged", call => {
  const result = { inner: 0 };
  for (const returned of [undefined, result]) {
    const cases = { onNone: () => returned, onSome: () => returned };
    assert.ok(Object.is(call.match(none(), cases), returned));
    assert.ok(Object.is(call.match(some(0), cases), returned));
  }
});

test("making the one-argument match calls neither case", () => {
  const onNone = recorder("none");
  const onSome = recorder("some");
  match({ onNone: onNone.callback, onSome: onSome.callback });
  assert.deepEqual([onNone.calls, onSome.calls], [[], []]);
});

forEachStyle("an error from a callback arrives as the same object", call => {
  const error = new Error("thrown by a callback");
  const raise = () => {
    throw error;
  };
  const isSame = thrown => thrown === error;
  assert.throws(() => call.map(some(0), raise), isSame);
  assert.throws(() => call.flatMap(some(0), raise), isSame);
  const cases = { onNone: raise, onSome: raise };
  assert.throws(() => call.match(none(), cases), isSame);
  assert.throws(() => call.match(some(0), cases), isSame);
});
