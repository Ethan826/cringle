// The types of pipe in src/generic/pipe.ts. Each step has a type of its own, so
// a link that TypeScript got wrong shows. Each case is a small program given to
// the compiler with the options of src/tsconfig.json, through the helpers in
// test/programs.mjs. Runs under `bun test` and `node --test`.
import { checkPrograms, helperLines } from "./programs.mjs";

const mostSteps = 9;
const counts = Array.from({ length: mostSteps + 1 }, (_, count) => count);

/**
 * Ten types, T0 to T10, that differ from each other, a step sN from each
 * type to the next, and a step wrongN that takes another type and gives TN.
 */
const header = [
  ...helperLines,
  ...Array.from(
    { length: mostSteps + 2 },
    (_, n) => `type T${n} = { t${n}: ${n} };`,
  ),
  "type Other = { other: true };",
  "declare const t0: T0;",
  ...Array.from(
    { length: mostSteps + 1 },
    (_, index) =>
      `declare const s${index + 1}: (x: T${index}) => T${index + 1};`,
  ),
  ...Array.from(
    { length: mostSteps },
    (_, index) =>
      `declare const wrong${index + 1}: (x: Other) => T${index + 1};`,
  ),
];

/** The steps s1 to sN, with the step at `position` replaced, if given. */
const stepsOf = (count, position, replaced) =>
  Array.from({ length: count }, (_, index) =>
    index + 1 === position ? replaced : `s${index + 1}`,
  );
/** The steps s1 to sN, with wrongP in place of sP. */
const withWrong = (count, position) =>
  stepsOf(count, position, `wrong${position}`);
const pipeOf = steps => `pipe(${["t0", ...steps].join(", ")})`;

/** Each program that must compile, by the fact it shows. */
const accepted = {
  ...Object.fromEntries(
    counts.map(count => [
      `pipe infers each of ${count} steps from the one before it`,
      [
        `const a = ${pipeOf(stepsOf(count))};`,
        `export const b: Equal<typeof a, T${count}> = true;`,
      ],
    ]),
  ),
  "pipe with a step of type any gives unknown": [
    "declare const step: any;",
    "const a = pipe(1, step);",
    "export const b: Equal<typeof a, unknown> = true;",
  ],
  "pipe with no step gives the type of its value": [
    'const a = pipe("x" as const);',
    'export const b: Equal<typeof a, "x"> = true;',
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  ...Object.fromEntries(
    counts.slice(1).flatMap(count =>
      Array.from({ length: count }, (_, index) => [
        `pipe with ${count} steps refuses a wrong input at step ${index + 1}`,
        {
          code: 2345,
          wrong: [
            `export const wrong = ${pipeOf(withWrong(count, index + 1))};`,
          ],
          right: [`export const wrong = ${pipeOf(stepsOf(count))};`],
        },
      ]),
    ),
  ),
  "pipe refuses ten steps": {
    code: 2554,
    wrong: [`export const wrong = ${pipeOf(stepsOf(mostSteps + 1))};`],
    right: [`export const wrong = ${pipeOf(stepsOf(mostSteps))};`],
  },
};

checkPrograms({ name: "pipe", header, accepted, rejected });
