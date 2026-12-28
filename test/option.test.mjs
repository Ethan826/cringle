// The behavior of src/option.ts. The laws are checked on every option and
// every function over three values, and each expected result comes from a
// plain table, never from the library's own map or flatMap. Runs under
// `bun test` and `node --test`.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as Module from "../src/option.ts";
import {
  flatMap,
  fromNullishOr,
  isNone,
  isSome,
  map,
  match,
  none,
  some,
} from "../src/option.ts";

/** The three values. */
const values = [0, 1, 2];
const optionCount = 4;
const valueFunctionCount = 27;
const optionFunctionCount = 64;

// A plain option is null when absent, and a one-element array when present.
const plainNone = null;
const plainOptions = [plainNone, ...values.map(value => [value])];
const fromPlain = plain => (plain === plainNone ? none() : some(plain[0]));
/** The plain form of a library option, after checking it is one or other. */
const toPlain = option => {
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
const valueTables = tablesTo(values);
const optionTables = tablesTo(plainOptions);
const valueFunction = table => value => table[value];
const optionFunction = table => value => fromPlain(table[value]);

const plainMap = (plain, table) =>
  plain === plainNone ? plainNone : [table[plain[0]]];
const plainFlatMap = (plain, table) =>
  plain === plainNone ? plainNone : table[plain[0]];

/** The two ways to call `match`, `map` and `flatMap`. */
const styles = {
  direct: combinator => (option, argument) => combinator(option, argument),
  piped: combinator => (option, argument) => combinator(argument)(option),
};
const forEachStyle = (name, check) => {
  for (const [style, call] of Object.entries(styles))
    test(`${name} (${style})`, () =>
      check({ map: call(map), flatMap: call(flatMap), match: call(match) }));
};

const identity = value => value;
const compose = (later, first) => value => later(first(value));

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

/** A callback that records the arguments of each call. */
const recorder = result => {
  const calls = [];
  const callback = (...args) => {
    calls.push(args);
    return result;
  };
  return { calls, callback };
};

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
