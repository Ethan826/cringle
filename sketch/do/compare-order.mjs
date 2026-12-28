// Lean supplies the inputs, HTTP trace and terminal outcome. Check the
// entire input grid here so a missing or duplicated row fails the run.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as O from "./option.ts";
import * as R from "./result.ts";
import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import { handle } from "./handler.ts";
import { classified, fixed, http, online, total } from "./price.ts";

const prices = [0, 1, 4, 94906265];
const responses = [...prices, "BadCount", "Unavailable"];
const remaining = new Set();
for (const item of [null, "", "tea", "café"])
  for (const count of ["BadCount", 0, 1, 3, 94906265])
    for (const mode of ["fixed", "online", "classified"])
      for (const reply of mode === "fixed" ? prices : responses)
        remaining.add(JSON.stringify([item, count, mode, reply]));

const result = value =>
  typeof value === "number" ? R.succeed(value) : R.fail(value);

function outcome(exit) {
  switch (exit._tag) {
    case "Done":
      assert.ok(Number.isSafeInteger(exit.value));
      return ["Done", exit.value];
    case "Failure":
      return ["Failure", exit.error];
    case "None":
      return ["None"];
    default:
      assert.fail("Unexpected open request");
  }
}

function observe([item, count, mode, reply]) {
  const name = item === null ? O.none() : O.some(item);
  const order = total(name, result(count));
  const handler =
    mode === "fixed" ? fixed(reply) : { online, classified }[mode];
  const asked = [];
  const answer = handle(http, key => {
    asked.push(key);
    return P.succeed(result(reply));
  });
  const exit = pipe(order, handler, answer, P.run);
  return [asked, outcome(exit)];
}

const cases = JSON.parse(readFileSync(process.argv[2], "utf8"));
for (const [input, expected] of cases) {
  const key = JSON.stringify(input);
  assert.ok(remaining.delete(key), "Unexpected or duplicate input " + key);
  assert.deepEqual(observe(input), expected, key);
}
assert.equal(remaining.size, 0, "Missing Lean cases");
console.log(
  `Order.lean and TypeScript agree on ${cases.length} HTTP traces and outcomes`,
);
