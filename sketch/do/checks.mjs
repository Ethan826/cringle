import { pipe } from "./pipe.ts";
import assert from "node:assert/strict";
import { Option as O, Result as R, replace } from "./core.ts";
import { parseOrder } from "./order.ts";

const replaceResult = replace(R.functor);
const replaceOption = replace(O.functor);
assert.deepEqual(
  parseOrder(" tea ", "3"),
  R.succeed({ item: "tea", count: 3 }),
);
assert.deepEqual(parseOrder("", "0"), R.fail("MissingItem"));
assert.deepEqual(parseOrder("tea", "0"), R.fail("BadCount"));
assert.deepEqual(
  pipe(parseOrder("", "2"), replaceResult(true)),
  R.fail("MissingItem"),
);
assert.deepEqual(pipe(O.some(0), replaceOption(true)), O.some(true));

for (const [M, pure, stop] of [
  [O, O.some, O.none()],
  [R, R.succeed, R.fail("bad")],
]) {
  for (const x of [pure(2), stop])
    for (const y of [pure(3), stop]) {
      const sum = M.gen(function* () {
        return (yield* x) + (yield* y);
      });
      const addToY = a =>
        pipe(
          y,
          M.map(b => a + b),
        );
      assert.deepEqual(sum, pipe(x, M.flatMap(addToY)));
    }
  const events = [];
  const failed = M.gen(function* () {
    try {
      try {
        yield* pure(1);
        events.push("before");
        yield* stop;
        events.push("after");
      } finally {
        events.push("inner");
      }
    } finally {
      events.push("outer");
    }
  });
  assert.deepEqual(failed, stop);
  assert.deepEqual(events, ["before", "inner", "outer"]);
  assert.throws(
    () =>
      M.gen(function* () {
        try {
          yield* stop;
        } finally {
          throw Error("cleanup");
        }
      }),
    /cleanup/,
  );
  assert.throws(
    () =>
      M.gen(function* () {
        try {
          yield* stop;
        } finally {
          yield* stop;
        }
      }),
    /cleanup/,
  );
  assert.equal(
    M.gen(function* () {
      let n = 0;
      for (let i = 0; i < 100000; i++) n += yield* pure(1);
      return n;
    }).value,
    100000,
  );
}
console.log(
  "Order, generic map, sequencing, early exit, cleanup and 100k steps passed",
);
let errors = 0;
const required = R.fromOption(() => {
  errors++;
  return "missing";
});
assert.deepEqual(required(O.some(2)), R.succeed(2));
assert.equal(errors, 0);
assert.deepEqual(required(O.none()), R.fail("missing"));
assert.equal(errors, 1);
assert.deepEqual(parseOrder(undefined, "3"), R.fail("MissingItem"));
console.log("Explicit, lazy Option conversion passed");

const increment = n => n + 1;
const double = n => n * 2;
assert.equal(pipe(3, increment, double, String), "8");
