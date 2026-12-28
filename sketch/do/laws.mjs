import assert from "node:assert/strict";
import * as O from "./option.ts";
import * as R from "./result.ts";
import { pipe } from "./pipe.ts";
import * as P from "./program.ts";

function observe(outcome, successTag = "Done") {
  switch (outcome._tag) {
    case successTag:
      return ["Done", outcome.value];
    case "None":
      return ["None"];
    case "Failure":
      return ["Failure", outcome.error];
    default:
      assert.fail(`Unexpected outcome tag ${outcome._tag}`);
  }
}

for (const [name, M, pure, successTag, firstStop, secondStop] of [
  ["Option", O, O.some, "Some", O.none(), O.none()],
  ["Result", R, R.succeed, "Success", R.fail({ step: 1 }), R.fail({ step: 2 })],
]) {
  for (const value of [undefined, 0, { item: "tea" }]) {
    assert.deepEqual(
      observe(P.run(pure(value))),
      ["Done", value],
      `${name} pure`,
    );
  }

  for (const source of [pure(0), pure(2), firstStop]) {
    const expectedCalls = source === firstStop ? [] : [source.value];
    const calls = [];
    const map = n => {
      calls.push(n);
      return { doubled: n * 2 };
    };
    const bind = n => {
      calls.push(n);
      return n === 0 ? secondStop : pure({ doubled: n * 2 });
    };

    const mapped = observe(pipe(source, M.map(map)), successTag);
    assert.deepEqual(calls.splice(0), expectedCalls, `${name} map calls`);
    assert.deepEqual(
      observe(pipe(source, P.map(map), P.run)),
      mapped,
      `${name} map`,
    );
    assert.deepEqual(
      calls.splice(0),
      expectedCalls,
      `${name} widened map calls`,
    );

    const bound = observe(pipe(source, M.flatMap(bind)), successTag);
    assert.deepEqual(calls.splice(0), expectedCalls, `${name} bind calls`);
    const program = P.gen(function* () {
      return yield* bind(yield* source);
    });
    assert.deepEqual(observe(P.run(program)), bound, `${name} bind`);
    assert.deepEqual(calls, expectedCalls, `${name} widened bind calls`);
  }
}

const error = { code: "BadCount" };
for (const [first, second, expected, expectedVisits] of [
  [
    O.some("tea"),
    R.succeed(2),
    ["Done", { first: "tea", second: 2 }],
    ["first", "second", "done"],
  ],
  [O.none(), R.fail(error), ["None"], ["first"]],
  [R.fail(error), O.none(), ["Failure", error], ["first"]],
  [O.some("tea"), R.fail(error), ["Failure", error], ["first", "second"]],
  [R.succeed(2), O.none(), ["None"], ["first", "second"]],
]) {
  const visits = [];
  const program = P.gen(function* () {
    visits.push("first");
    const a = yield* first;
    visits.push("second");
    const b = yield* second;
    visits.push("done");
    return { first: a, second: b };
  });

  assert.deepEqual(
    observe(P.run(program)),
    expected,
    "mixed sequencing outcome",
  );
  assert.deepEqual(visits, expectedVisits, "mixed sequencing visits");
}

console.log(
  "Widening witnesses passed for pure, map, bind, and mixed sequencing",
);
