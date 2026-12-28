// The comparison of two versions says "slower" or "faster" only when every
// round agrees. These cases use invented times, so they need no quiet machine.
import assert from "node:assert/strict";
import { test } from "node:test";
import { checkAnswer, deepest, heldBy } from "./timings/checks.mjs";
import {
  chanceOfFalseVerdict,
  compareRounds,
  orderOf,
} from "./timings/verdict.mjs";

const round = (before, after, answers = [7, 7]) => ({
  before: { loop: { time: before, answer: answers[0] } },
  after: { loop: { time: after, answer: answers[1] } },
});
const six = (before, after) => Array(6).fill(round(before, after));
const row = (verdict, before, after, ratio) => [
  { name: "loop", before, after, ratio, verdict },
];

test("timings: a slowdown of a tenth in every round is slower", () => {
  assert.deepEqual(compareRounds(six(100, 110)), row("slower", 100, 110, 1.1));
});
test("timings: less time in every round is faster", () => {
  assert.deepEqual(compareRounds(six(100, 50)), row("faster", 100, 50, 0.5));
});
test("timings: one round that disagrees leaves no difference", () => {
  const rounds = [...six(100, 110), round(100, 90)];
  assert.deepEqual(
    compareRounds(rounds),
    row("no difference shown", 100, 110, 1.1),
  );
});
test("timings: equal times are no difference", () => {
  assert.deepEqual(
    compareRounds(six(100, 100)),
    row("no difference shown", 100, 100, 1),
  );
});
test("timings: refuses fewer than six rounds", () => {
  assert.throws(() => compareRounds(six(1, 1).slice(1)), {
    message: "5 rounds, and a verdict needs at least 6",
  });
});
test("timings: refuses versions that did different work", () => {
  assert.throws(() => compareRounds([...six(1, 1), round(1, 1, [7, 8])]), {
    message: "loop: the answers differ, 7 and 8",
  });
});
test("timings: refuses versions with different cases", () => {
  const odd = { before: { loop: { time: 1, answer: 7 } }, after: {} };
  assert.throws(() => compareRounds([...six(1, 1), odd]), {
    message: "the versions measured different cases",
  });
});
test("timings: refuses rounds without a case", () => {
  assert.throws(() => compareRounds(Array(6).fill({ before: {}, after: {} })), {
    message: "no case was measured",
  });
});
test("timings: a verdict by chance is likelier in a longer table", () => {
  assert.equal(chanceOfFalseVerdict(6, 1), 2 / 64);
  assert.equal(chanceOfFalseVerdict(6, 15).toFixed(2), "0.38");
  assert.equal(chanceOfFalseVerdict(10, 15).toFixed(2), "0.03");
});
test("timings: the versions take turns at going first", () => {
  assert.deepEqual([0, 1, 2].map(orderOf), [
    ["before", "after"],
    ["after", "before"],
    ["before", "after"],
  ]);
});

test("timings: refuses a wrong answer, and one that is no number", () => {
  checkAnswer("loop", 7, 7);
  assert.throws(() => checkAnswer("loop", 7, 0), {
    message: "loop: the answer is 0, expected 7",
  });
  assert.throws(() => checkAnswer("loop", 7, NaN), {
    message: "loop: the answer is NaN, expected 7",
  });
});
test("depth: finds the limit to within 100 when it does not move", () => {
  for (const limit of [90, 250, 1562, 5000]) {
    const found = deepest(count => count <= limit);
    assert.ok(found <= limit && limit - found <= 100, `${found} of ${limit}`);
  }
});
test("depth: refuses a block that does not work once", () => {
  assert.throws(() => deepest(() => false), {
    message: "one block alone does not work",
  });
});
test("depth: refuses to name a limit that it did not reach", () => {
  assert.throws(() => deepest(() => true), {
    message: "32000 blocks still work, so the limit is unknown",
  });
});

const overflow = RangeError("Maximum call stack size exceeded");
const other = Error("a broken block");
const raise = error => () => {
  throw error;
};
const ran = exit => () => exit;
test("depth: a program holds when it is done", () => {
  assert.equal(heldBy(ran({ _tag: "Done", value: 1 })), true);
});
const overflowed = {
  "is thrown": raise(overflow),
  "is the defect": ran({ _tag: "Defect", error: overflow }),
  "is a cleanup error": ran({ _tag: "CleanupFailed", errors: [overflow] }),
};
for (const [where, work] of Object.entries(overflowed))
  test(`depth: a program does not hold when the overflow ${where}`, () => {
    assert.equal(heldBy(work), false);
  });
const broken = {
  "is thrown": raise(other),
  "is the defect": ran({ _tag: "Defect", error: other }),
};
for (const [where, work] of Object.entries(broken))
  test(`depth: passes on another error that ${where}`, () => {
    assert.throws(() => heldBy(work), other);
  });
