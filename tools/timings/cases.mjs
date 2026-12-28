// What the timings measure. Every case is a function that does a fixed amount
// of work and returns a number that depends on it. `per` says how many
// operations that is, so that a time can be given for one. `expected` is the
// right answer.
const names = 25_000;
const runs = 5_000;
const calls = 1_000_000;
/** The length of n0 to n24999 together. */
const lengthOfNames = 138_890;
/** 1 + 2 + ... up to the number of calls. */
const sumOfCalls = (calls * (calls + 1)) / 2;

/** The files of one version of the sketch, and one operation to handle. */
export const load = async root => {
  const from = path => import(`${root}/sketch/${path}.ts`);
  return {
    result: await from("do/result"),
    pipe: (await from("do/pipe")).pipe,
    ...(await from("tracked/program")),
    ...(await from("tracked/run")),
    ensuring: (await from("tracked/exits")).ensuring,
    catchTag: (await from("tracked/recover")).catchTag,
    scoped: (await from("tracked/effects")).scoped,
    handle: (await from("tracked/handler")).handle,
    ask: (await from("tracked/handler")).operation()("timings/Ask"),
  };
};

const repeat = (times, work) => () => {
  let sum = 0;
  for (let i = 0; i < times; i++) sum += work(i);
  return sum;
};

/** The loop that Hodos asked about: two checks for each name of a path. */
const loopCases = ({ result, gen, fn, run }) => {
  const items = Array.from({ length: names }, (_, i) => `n${i}`);
  const isText = text =>
    text.length > 0 ? result.succeed(text) : result.fail("empty");
  const isShort = text =>
    text.length < 256 ? result.succeed(text) : result.fail("long");
  const thenShort = result.flatMap(isShort);
  const steps = function* (text) {
    return yield* isShort(yield* isText(text));
  };
  const checkOnce = fn(steps);
  const ok = exit => Number(exit._tag === "Success" || exit._tag === "Done");
  const each = check => ({
    per: names,
    expected: names,
    work: repeat(names, i => ok(check(items[i]))),
  });
  return {
    "loop: flatMap": each(text => thenShort(isText(text))),
    "loop: Result.gen, new block for each name": each(text =>
      result.gen(function* () {
        return yield* isShort(yield* isText(text));
      }),
    ),
    "loop: Program.gen, new block for each name": each(text =>
      run(
        gen(function* () {
          return yield* isShort(yield* isText(text));
        }),
      ),
    ),
    "loop: fn, defined once": each(text => run(checkOnce(text))),
    "loop: one Program.gen around it, fn inside": {
      per: names,
      expected: lengthOfNames,
      work: () => {
        const all = gen(function* () {
          let sum = 0;
          for (const text of items) sum += (yield* checkOnce(text)).length;
          return sum;
        });
        return run(all).value;
      },
    },
  };
};

/** The blocks whose depth is measured. */
export const blockNames = ["ensuring", "scoped", "catchTag", "handle"];
/** Each block of the library around a program that succeeds with 1. */
export const wrappers = lib => {
  const one = lib.succeed(1);
  return {
    ensuring: lib.ensuring(lib.succeed(0)),
    scoped: lib.scoped,
    catchTag: lib.catchTag("Stop", () => one),
    handle: lib.handle(lib.ask, () => one),
  };
};
const blockCases = lib => {
  const stop = lib.result.fail({ _tag: "Stop" });
  const wrap = wrappers(lib);
  const one = lib.succeed(1);
  const runOf = program => ({
    per: runs,
    expected: runs,
    work: repeat(runs, () => lib.run(program).value),
  });
  const unused = Object.entries(wrap).map(([name, around]) => [
    `block: ${name}, nothing to do`,
    runOf(around(one)),
  ]);
  return {
    "block: none": runOf(one),
    ...Object.fromEntries(unused),
    "block: catchTag that recovers": runOf(wrap.catchTag(stop)),
    "block: handle, asked once": runOf(wrap.handle(lib.ask(0))),
  };
};

const pipeCases = ({ pipe }) => {
  const next = n => n + 1;
  const twice = n => n * 2;
  const half = n => n / 2;
  const callOf = work => ({
    per: calls,
    expected: sumOfCalls,
    work: repeat(calls, work),
  });
  return {
    "pipe: one step": callOf(i => pipe(i, next)),
    "pipe: three steps": callOf(i => pipe(i, next, twice, half)),
    "pipe: three nested calls": callOf(i => half(twice(next(i)))),
  };
};

/** Every case for one version, by name. */
export const casesOf = lib => ({
  ...loopCases(lib),
  ...blockCases(lib),
  ...pipeCases(lib),
});
