// Checks the monad laws on every small program. Two programs are equal if they
// do the same work in the same order and end with the same exit. Each pair runs
// inside each context below, without an abort and with one at each step.
import assert from "node:assert/strict";
import { fail } from "../../do/result.ts";
import { addFinalizer, promise, scoped, sync } from "../effects.ts";
import { ensuring } from "../exits.ts";
import { handle, operation } from "../handler.ts";
import { gen, monad, succeed } from "../program.ts";
import { catchTag } from "../recover.ts";
import { runPromiseExit } from "../run.ts";

const ask = operation()("laws/Ask");
const flatMap = (program, next) => monad.flatMap(next)(program);

/** One world for each run. It records the work and may abort during a step. */
const worldOf = (abortAt, isAsync) => {
  const events = [];
  const controller = new AbortController();
  let steps = 0;
  const work = (name, value) => {
    steps += 1;
    events.push(`${name} ${value}`);
    if (steps === abortAt) controller.abort("abort");
    return value + 1;
  };
  const step = (name, value) =>
    isAsync
      ? promise(async () => work(name, value))
      : sync(() => work(name, value));
  return { events, controller, step, steps: () => steps };
};

// Each kind of program is a function of the world and of a value, so that it
// also serves as the callback of flatMap. Every one of them uses the value.
const leaves = {
  ret: () => value => succeed(value * 2),
  step: world => value => world.step("step", value),
  throwing: world => value =>
    flatMap(world.step("throwing", value), found =>
      sync(() => {
        throw Error(`thrown ${found}`);
      }),
    ),
  raise: () => value =>
    gen(function* () {
      throw Error(`raised ${value}`);
    }),
  stop: () => value => fail({ _tag: "Stop", value }),
  ask: () => value => ask(value),
  halt: world => value =>
    gen(function* () {
      world.controller.abort("halt");
      return value;
    }),
};
const finalizer = (world, value) =>
  gen(function* () {
    yield* addFinalizer(world.step("release", value));
    return value + 3;
  });
const wrappers = {
  ensuring: inner => world => value =>
    ensuring(world.step("cleanup", value))(inner(world)(value)),
  scoped: inner => world => value =>
    scoped(flatMap(finalizer(world, value), inner(world))),
  recover: inner => world => value =>
    catchTag("Stop", error => world.step("recover", error.value))(
      inner(world)(value),
    ),
  caught: inner => world => value =>
    gen(function* () {
      try {
        return yield* inner(world)(value);
      } catch (error) {
        return yield* world.step("caught", error.message.length);
      }
    }),
  last: inner => world => value =>
    gen(function* () {
      try {
        return yield* inner(world)(value);
      } finally {
        world.events.push(`last ${value}`);
      }
    }),
};
const small = Object.entries(leaves);
const wrapped = small.flatMap(([name, leaf]) =>
  Object.entries(wrappers).map(([outer, wrap]) => [
    `${outer}(${name})`,
    wrap(leaf),
  ]),
);
/** Every leaf, and every leaf in one wrapper. */
const kinds = [...small, ...wrapped];

/** What stands around both sides of a law. */
const contexts = {
  plain: program => program,
  ensuring: (program, world) => ensuring(world.step("outer", 0))(program),
  recovered: program => catchTag("Stop", () => succeed("recovered"))(program),
};

const observe = async (make, context, abortAt, isAsync) => {
  const world = worldOf(abortAt, isAsync);
  const answer = handle(ask, value => world.step("answer", value));
  const program = answer(contexts[context](make(world), world));
  const exit = await runPromiseExit(program, world.controller.signal);
  const shown = JSON.stringify(exit, (_, value) =>
    value instanceof Error ? `Error ${value.message}` : value,
  );
  return { events: world.events, exit: shown, steps: world.steps() };
};

const seen = {};
let runs = 0;
const failures = [];
const compare = async (law, names, left, right) => {
  for (const context of Object.keys(contexts))
    for (const isAsync of [false, true]) {
      const { steps } = await observe(left, context, 0, isAsync);
      for (let abortAt = 0; abortAt <= steps; abortAt += 1) {
        const one = await observe(left, context, abortAt, isAsync);
        const other = await observe(right, context, abortAt, isAsync);
        runs += 1;
        const { _tag, primary } = JSON.parse(one.exit);
        const tag = primary?._tag ?? _tag;
        seen[tag] = (seen[tag] ?? 0) + 1;
        try {
          assert.deepEqual(other, one);
        } catch {
          failures.push({ law, names, context, abortAt, isAsync, one, other });
        }
      }
    }
};

// A planted mistake, to show that the comparison can fail.
const [, , planted] = process.argv;
const bind =
  planted === "twice"
    ? (program, next) =>
        flatMap(program, value => flatMap(next(value), () => next(value)))
    : flatMap;

for (const [name, kind] of kinds) {
  const left = world => bind(succeed(2), kind(world));
  await compare("left identity", [name], left, world => kind(world)(2));
  const right = world => bind(kind(world)(2), monad.of);
  await compare("right identity", [name], right, world => kind(world)(2));
}
// The first two may have a wrapper. The third is a leaf, to bound the search.
for (const [firstName, first] of kinds)
  for (const [secondName, second] of kinds)
    for (const [thirdName, third] of small)
      await compare(
        "associativity",
        [firstName, secondName, thirdName],
        world => bind(bind(first(world)(2), second(world)), third(world)),
        world =>
          bind(first(world)(2), value =>
            bind(second(world)(value), third(world)),
          ),
      );

const triples = kinds.length ** 2 * small.length;
console.log(`laws: ${kinds.length} programs, ${triples} triples, ${runs} runs`);
console.log("reached:", JSON.stringify(seen));
console.log(`${failures.length} broken laws`);
for (const failure of failures.slice(0, 3)) console.log(failure);
const exits = ["Done", "Failure", "Defect", "Cancelled"];
const missed = exits.filter(exit => !seen[exit]);
if (missed.length) console.log("never reached:", missed.join());
process.exitCode = failures.length || missed.length ? 1 : 0;
