import assert from "node:assert/strict";
import * as O from "./option.ts";
import * as R from "./result.ts";
import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import { order } from "./widening.ts";

const bad = R.fail("BadCount");
assert.deepEqual(P.run(order(O.some("tea"), R.succeed(2))), {
  _tag: "Done",
  value: { item: "tea", count: 2 },
});
assert.equal(P.run(order(O.none(), bad)), O.none());
assert.equal(P.run(order(O.some("tea"), bad)), bad);
assert.deepEqual(
  P.run(
    P.gen(function* () {
      return O.none();
    }),
  ),
  { _tag: "Done", value: O.none() },
);
assert.deepEqual(
  pipe(
    O.some(42),
    P.map(n => n + 1),
    P.run,
  ),
  {
    _tag: "Done",
    value: 43,
  },
);
assert.equal(
  pipe(
    bad,
    P.map(n => n + 1),
    P.run,
  ),
  bad,
);
const events = [];
const task = P.gen(function* () {
  try {
    events.push("start");
    yield* order(O.none(), bad);
    events.push("after");
  } finally {
    events.push("close");
  }
});
assert.deepEqual(events, []);
assert.equal(P.run(task), O.none());
assert.equal(P.run(task), O.none());
assert.deepEqual(events, ["start", "close", "start", "close"]);
console.log(
  "Widening, data vs sequencing, first stop, cleanup and repeatability passed",
);
