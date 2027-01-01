// The types of a step saved from flatMap of src/data/option.ts and
// src/data/result.ts when its callback is a choice between two functions. The
// step takes only a value that both functions accept. Each case is a small
// program given to the compiler with the options of src/tsconfig.json, through
// the helpers in test/programs.mjs, and starts with the lines in
// test/steps-header.mjs. Runs under `bun test` and `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./steps-header.mjs";

/** The first lines of each program: a flag that chooses a callback. */
const choose = (module, first, second) => [
  "declare const flag: boolean;",
  "const next = flag",
  `  ? (n: number) => ${module}.${first}`,
  `  : ${second};`,
];

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "Option.flatMap takes a choice whose inputs overlap": [
    ...choose("O", "some(n)", "(v: number | string) => O.some(String(v))"),
    "const a = O.flatMap(next)(O.some(1));",
    "export const b: Equal<typeof a, O.Option<number | string>> = true;",
    "const c = pipe(O.some(1), O.flatMap(next));",
    "export const d: Equal<typeof c, O.Option<number | string>> = true;",
  ],
  "Result.flatMap takes a choice whose inputs overlap": [
    ...choose("R", "succeed(n)", "(v: number | string) => R.succeed(`${v}`)"),
    "const a = R.flatMap(next)(R.succeed(1));",
    "type Both = R.Result<number | string, never>;",
    "export const b: Equal<typeof a, Both> = true;",
    "const c = pipe(R.succeed(1), R.flatMap(next));",
    "export const d: Equal<typeof c, Both> = true;",
  ],
};

/**
 * A refused program and its twin, whose second callback takes a number.
 * `first` and `second` are the bodies of the two callbacks, and `last` the
 * line that uses the choice.
 */
const refuse = (module, first, second, last) => ({
  code: 2345,
  wrong: [...choose(module, first, `(s: string) => ${second}`), last],
  right: [...choose(module, first, `(s: number) => ${second}`), last],
  line: 5,
});

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "a saved Option.flatMap refuses a choice of inputs, same output": refuse(
    "O",
    "some(n + 1)",
    "O.some(Number(s))",
    "export const wrong = O.flatMap(next)(O.some(1));",
  ),
  "a saved Option.flatMap refuses a choice of inputs, two outputs": refuse(
    "O",
    "some(n)",
    "O.some(`${s}!`)",
    "export const wrong = O.flatMap(next)(O.some(1));",
  ),
  "Option.flatMap in a pipe refuses a choice of inputs": refuse(
    "O",
    "some(n)",
    "O.some(`${s}!`)",
    "export const wrong = pipe(O.some(1), O.flatMap(next));",
  ),
  "a saved Result.flatMap refuses a choice of inputs, same output": refuse(
    "R",
    "succeed(n + 1)",
    "R.succeed(Number(s))",
    "export const wrong = R.flatMap(next)(R.succeed(1));",
  ),
  "a saved Result.flatMap refuses a choice of inputs, two outputs": refuse(
    "R",
    "succeed(n)",
    "R.succeed(`${s}!`)",
    "export const wrong = R.flatMap(next)(R.succeed(1));",
  ),
  "Result.flatMap in a pipe refuses a choice of inputs": refuse(
    "R",
    "succeed(n)",
    "R.succeed(`${s}!`)",
    "export const wrong = pipe(R.succeed(1), R.flatMap(next));",
  ),
};

checkPrograms({ name: "choice", header, accepted, rejected });
