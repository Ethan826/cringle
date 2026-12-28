// Adapted from Hodos test/domain/laws.ts. See THIRD_PARTY_NOTICES.txt.
import assert from "node:assert/strict";
import * as fc from "fast-check";
import * as O from "./option.ts";
import * as R from "./result.ts";
import { pipe } from "./pipe.ts";

const identity = x => x;
const compose = f => g => x => f(g(x));
const input = fc.integer();
const change = fc.func(input);
const runs = 100;

const check = async (name, inputs, law) => {
  try {
    await fc.assert(fc.property(...inputs, law), { numRuns: runs });
  } catch (cause) {
    throw new Error(name, { cause });
  }
};

const checkMonad = async (name, instance, stop) => {
  const { of, map, flatMap, ap } = instance;
  const wrap = arbitrary => fc.oneof(arbitrary.map(of), stop);
  const value = wrap(input);
  const step = fc.func(value);
  const wrapped = wrap(change);
  const law = (label, inputs, test) => check(name + " " + label, inputs, test);

  await law("map identity", [value], x => {
    assert.deepEqual(pipe(x, map(identity)), x);
  });
  await law("map composition", [value, change, change], (x, f, g) => {
    const both = a => g(f(a));
    assert.deepEqual(pipe(x, map(f), map(g)), pipe(x, map(both)));
  });
  await law("ap identity", [value], x => {
    assert.deepEqual(pipe(of(identity), ap(x)), x);
  });
  await law("homomorphism", [input, change], (x, f) => {
    assert.deepEqual(pipe(of(f), ap(of(x))), of(f(x)));
  });
  await law("interchange", [wrapped, input], (f, x) => {
    const atX = fn => fn(x);
    assert.deepEqual(pipe(f, ap(of(x))), pipe(of(atX), ap(f)));
  });
  await law("ap composition", [wrapped, wrapped, value], (f, g, x) => {
    const composed = pipe(of(compose), ap(f), ap(g), ap(x));
    const inner = pipe(g, ap(x));
    assert.deepEqual(composed, pipe(f, ap(inner)));
  });
  await law("left identity", [input, step], (x, f) => {
    assert.deepEqual(pipe(of(x), flatMap(f)), f(x));
  });
  await law("right identity", [value], x => {
    assert.deepEqual(pipe(x, flatMap(of)), x);
  });
  await law("associativity", [value, step, step], (x, f, g) => {
    const both = a => pipe(f(a), flatMap(g));
    assert.deepEqual(pipe(x, flatMap(f), flatMap(g)), pipe(x, flatMap(both)));
  });
  await law("map coherence", [value, change], (x, f) => {
    const mapped = pipe(x, map(f));
    const lifted = a => of(f(a));
    assert.deepEqual(pipe(x, flatMap(lifted)), mapped);
    assert.deepEqual(pipe(of(f), ap(x)), mapped);
  });
  console.log(name + " passed 10 laws with " + runs + " trials each");
};

await checkMonad("Option", O.monad, fc.constant(O.none()));
await checkMonad("Result", R.monad, fc.string().map(R.fail));

// Both sides can fail. Distinct labels reveal which failure won.
const badFunction = R.fail("function");
const badArgument = R.fail("argument");
assert.equal(pipe(badFunction, R.monad.ap(badArgument)), badFunction);
