// Rule 8 says when a canceled run ends. These endless loops meet each condition
// of the rule, and each of them has to end. The controls break one condition.
import assert from "node:assert/strict";
import { test } from "node:test";
import { fail } from "../do/result.ts";
import {
  acquireRelease,
  addFinalizer,
  promise,
  scoped,
  sync,
} from "./effects.ts";
import { defect } from "./exit.ts";
import { ensuring } from "./exits.ts";
import { handle, operation } from "./handler.ts";
import { gen, succeed } from "./program.ts";
import { catchTag } from "./recover.ts";
import { runPromiseExit } from "./run.ts";

const mostRounds = 300;
const ask = operation()("ending/Ask");
const idle = succeed(0);
const caught = program =>
  gen(function* () {
    try {
      return yield* program;
    } catch {
      return 0;
    }
  });
/** A plain finally that asks a handler of its own, and lets nothing go on. */
const last = program =>
  gen(function* () {
    try {
      return yield* program;
    } finally {
      yield* handle(ask, () => idle)(ask(0));
    }
  });
const refusal = Error("refused");
const refusing = gen(function* () {
  throw refusal;
});
const recovered = catchTag("Stop", () => idle);

/** What one round of a loop does. Each of these reaches a checkpoint. */
const rounds = {
  sync: step => step(),
  promise: () => promise(async () => 0),
  ask: () => ask(0),
  throws: step =>
    caught(
      gen(function* () {
        yield* step();
        throw Error("round");
      }),
    ),
  stops: step =>
    recovered(
      gen(function* () {
        yield* step();
        yield* fail({ _tag: "Stop" });
      }),
    ),
  // The clause throws before it takes a step, and the loop goes on (F50).
  refuses: () => caught(handle(ask, () => refusing)(ask(0))),
  opens: step => scoped(acquireRelease(step(), () => step())),
  nested: step =>
    gen(function* () {
      for (let turn = 0; turn < 2; turn += 1) yield* ensuring(step())(step());
    }),
};
/** What stands around the round, inside the loop, and around the loop. */
const wrappers = {
  nothing: program => program,
  ensuring: ensuring(sync(() => 0)),
  scoped: program =>
    scoped(
      gen(function* () {
        yield* addFinalizer(idle);
        return yield* program;
      }),
    ),
  recovered,
  caught,
  last,
  handled: handle(ask, () => sync(() => 0)),
};

const roundsOf = async (makeRound, inside, around, abortAt) => {
  const controller = new AbortController();
  let steps = 0;
  let count = 0;
  const step = () =>
    sync(() => {
      steps += 1;
      if (steps === abortAt) controller.abort("why");
      return 0;
    });
  const loop = gen(function* () {
    while (count < mostRounds) {
      count += 1;
      if (count > abortAt + 1) controller.abort("why");
      yield* inside(makeRound(step));
    }
  });
  const program = handle(ask, () => idle)(around(loop));
  const exit = await runPromiseExit(program, controller.signal);
  return { count, exit };
};

test("rule 8: an endless loop that meets the conditions ends", async () => {
  for (const [round, makeRound] of Object.entries(rounds))
    for (const [inside, wrap] of Object.entries(wrappers))
      for (const [around, wrapAll] of Object.entries(wrappers))
        for (const abortAt of [1, 2, 3, 4, 5]) {
          const name = `${round} in ${inside} in ${around}, ${abortAt}`;
          const run = await roundsOf(makeRound, wrap, wrapAll, abortAt);
          assert.ok(run.count <= abortAt + 2, `${name}: ${run.count} rounds`);
          // An error that is on its way out at the checkpoint is kept (rule 9).
          if (run.exit._tag === "Defect") {
            assert.equal(round, "refuses", name);
            assert.equal(run.exit.error, refusal, name);
          } else assert.equal(run.exit._tag, "Cancelled", name);
        }
});

test("F50: the error of a clause is kept when it ends a canceled loop", async () => {
  const same = program => program;
  const run = await roundsOf(rounds.refuses, same, same, 2);
  assert.deepEqual(run.exit, defect(refusal));
});

test("rule 8: a finally that lets the loop go on is outside the rule", async () => {
  const jumps = program =>
    gen(function* () {
      for (;;)
        try {
          return yield* program;
        } finally {
          break;
        }
    });
  const same = program => program;
  for (const round of ["sync", "ask"]) {
    // The jump is in the loop itself, so the loop goes on after the close.
    const controller = new AbortController();
    let count = 0;
    const loop = gen(function* () {
      while (count < mostRounds) {
        count += 1;
        if (count === 3) controller.abort("why");
        try {
          yield* rounds[round](() => sync(() => 0));
        } finally {
          continue;
        }
      }
    });
    await runPromiseExit(handle(ask, () => idle)(loop), controller.signal);
    assert.equal(count, mostRounds, round);
  }
  // A jump in a generator that the loop calls does not wake the loop (rule 1).
  const run = await roundsOf(rounds.sync, jumps, same, 2);
  assert.ok(run.count <= 4, `${run.count} rounds`);
});
