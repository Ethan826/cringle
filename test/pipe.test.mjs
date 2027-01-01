// The behavior of pipe in src/generic/pipe.ts, for every number of steps from
// zero to nine and for a wrong step at every position. Runs under `bun test`
// and `node --test`.
import assert from "node:assert/strict";
import { test } from "node:test";
import * as Module from "../src/generic/pipe.ts";
import { pipe } from "../src/generic/pipe.ts";

const mostSteps = 9;
const counts = Array.from({ length: mostSteps + 1 }, (_, count) => count);

/**
 * Steps that record each call in `calls`, with the position of the step and
 * its arguments, and return a new object that names the step and holds the
 * input. So the result shows which steps ran, in which order and how often.
 */
const recordingSteps = count => {
  const calls = [];
  const steps = Array.from({ length: count }, (_, position) => (...args) => {
    calls.push({ position, args });
    return { position, input: args[0] };
  });
  return { calls, steps };
};

/** The nested calls that `pipe(start, ...steps)` stands for. */
const nested = (start, steps) =>
  steps.reduce((input, step) => step(input), start);

test("pipe with no step gives the same object back", () => {
  const start = { start: true };
  assert.ok(Object.is(pipe(start), start));
});

test("pipe gives the same as nested calls, for zero to nine steps", () => {
  const start = { start: true };
  for (const count of counts) {
    const piped = recordingSteps(count);
    const expected = recordingSteps(count);
    assert.deepEqual(
      pipe(start, ...piped.steps),
      nested(start, expected.steps),
      `${count} steps`,
    );
  }
});

test("each step runs once, in order, with the value of the one before", () => {
  const start = { start: true };
  for (const count of counts) {
    const { calls, steps } = recordingSteps(count);
    const result = pipe(start, ...steps);
    assert.deepEqual(
      calls.map(({ position }) => position),
      counts.slice(0, count),
      `${count} steps`,
    );
    for (const [index, { args }] of calls.entries()) {
      assert.equal(args.length, 1, `${count} steps, step ${index + 1}`);
      assert.ok(
        index === 0
          ? Object.is(args[0], start)
          : args[0].position === index - 1,
        `${count} steps, input of step ${index + 1}`,
      );
    }
    if (count > 0) assert.equal(result.position, count - 1);
  }
});

test("each step gets the very object that the step before returned", () => {
  const start = { start: true };
  for (const count of counts) {
    const returned = [];
    const inputs = [];
    const steps = Array.from({ length: count }, () => input => {
      inputs.push(input);
      const made = { made: returned.length };
      returned.push(made);
      return made;
    });
    const result = pipe(start, ...steps);
    assert.ok(Object.is(result, count === 0 ? start : returned.at(-1)));
    for (const [index, input] of inputs.entries())
      assert.ok(Object.is(input, index === 0 ? start : returned[index - 1]));
  }
});

/** True for the `TypeError` of `pipe`. */
const isPipeError = thrown =>
  thrown instanceof TypeError && thrown.message.startsWith("pipe ");

test("a step that is not a function throws before any step runs", () => {
  for (const count of counts.slice(1))
    for (let position = 0; position < count; position += 1)
      for (const wrong of [undefined, null, 5]) {
        const { calls, steps } = recordingSteps(count);
        const given = steps.with(position, wrong);
        assert.throws(
          () => pipe(0, ...given),
          isPipeError,
          `${count} steps, ${String(wrong)} at ${position + 1}`,
        );
        assert.deepEqual(calls, [], `${count} steps, at ${position + 1}`);
      }
});

test("ten steps that would all work throw before any step runs", () => {
  const { calls, steps } = recordingSteps(mostSteps + 1);
  assert.throws(() => pipe(0, ...steps), isPipeError);
  assert.deepEqual(calls, []);
  for (let position = 0; position <= mostSteps; position += 1) {
    const more = recordingSteps(mostSteps + 1);
    const given = more.steps.with(position, undefined);
    assert.throws(() => pipe(0, ...given), isPipeError);
    assert.deepEqual(more.calls, [], `undefined at ${position + 1}`);
  }
});

test("a step that throws runs once, its error arrives, and pipe stops", () => {
  for (const count of counts.slice(1))
    for (let position = 0; position < count; position += 1) {
      const error = new Error(`thrown by step ${position + 1}`);
      const { calls, steps } = recordingSteps(count);
      const raise = (...args) => {
        calls.push({ position, args });
        throw error;
      };
      const given = steps.with(position, raise);
      assert.throws(
        () => pipe(0, ...given),
        thrown => Object.is(thrown, error),
        `${count} steps, at ${position + 1}`,
      );
      assert.deepEqual(
        calls.map(({ position: ran }) => ran),
        counts.slice(0, position + 1),
        `${count} steps, at ${position + 1}`,
      );
    }
});

test("the module exports only pipe", () => {
  assert.deepEqual(Object.keys(Module), ["pipe"]);
});
