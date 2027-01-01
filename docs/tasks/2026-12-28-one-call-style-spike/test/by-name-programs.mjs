// The programs that give a function of the library to another function by
// name, or call it with an extra argument. A function such as reduce passes
// four arguments, and none of ours takes more than two. Both type tests about
// this share them. This file holds no test of its own.
import { checkPrograms } from "./programs.mjs";

/**
 * The programs for one function. `subject` is the type of its first argument
 * in a direct call, `callback` the type of its last one, and `output` the
 * type of its result.
 */
const programsFor = ({ name, subject, callback, output }) => {
  const types = [
    `type Subject = ${subject};`,
    `type Callback = ${callback};`,
    `type Output = ${output};`,
    "type Step = (subject: Subject) => Output;",
    "declare const subject: Subject;",
    "declare const callback: Callback;",
  ];
  const line = types.length + 1;
  const refused = (code, wrong, right) => ({
    code,
    line,
    wrong: [...types, `export const made${wrong};`],
    right: [...types, `export const made${right};`],
  });
  const indexed = ": (callback: Callback, index: number) => Step";
  const reducer =
    ": (subject: Subject, callback: Callback, index: number) => Output";
  return {
    accepted: {
      [`${name} by name, as a callback with two arguments and with one`]: [
        ...types,
        `export const two: (s: Subject, c: Callback) => Output = ${name};`,
        `export const one: (callback: Callback) => Step = ${name};`,
      ],
    },
    rejected: {
      [`${name} by name, where a third argument follows`]: refused(
        2322,
        `${reducer} = ${name}`,
        `${reducer} = (s, c) => ${name}(s, c)`,
      ),
      [`${name} by name, where an index follows the callback`]: refused(
        2322,
        `${indexed} = ${name}`,
        `${indexed} = c => ${name}(c)`,
      ),
      [`${name} by name in Array.from`]: refused(
        2769,
        ` = Array.from<Callback, Step>([callback], ${name})`,
        ` = Array.from<Callback, Step>([callback], c => ${name}(c))`,
      ),
      [`${name} with an extra argument`]: refused(
        2769,
        ` = ${name}(subject, callback, 0)`,
        ` = ${name}(subject, callback)`,
      ),
    },
  };
};

/** The programs for reduce, whose callback gets four arguments. */
const reducePrograms = ({ name, type, start, change }) => ({
  [`${name} by name in reduce`]: {
    code: 2769,
    wrong: [`export const out = [${change}].reduce(${name}, ${start});`],
    right: [
      `export const out = [${change}].reduce<${type}>(`,
      `  (before, step) => ${name}(before, step),`,
      `  ${start},`,
      ");",
    ],
  },
  [`${name} by name in reduce with a written type`]: {
    code: 2345,
    wrong: [
      `export const out = [${change}].reduce<${type}>(${name}, ${start});`,
    ],
    right: [
      `export const out = [${change}].reduce<${type}>(`,
      `  (before, step) => ${name}(before, step),`,
      `  ${start},`,
      ");",
    ],
  },
});

/**
 * Two programs for a function by name where the callback takes any value.
 * Without a guard on the extra arguments, the form for a whole type lets the
 * first one through, and the form for a pipe the second.
 */
const unknownPrograms = ({ name, subject, callback, output }) => {
  const known = subject.replace("unknown", "number");
  const refused = (type, right) => ({
    code: 2322,
    line: 2,
    wrong: [`type Given = ${type};`, `export const given: Given = ${name};`],
    right: [`type Given = ${type};`, `export const given: Given = ${right};`],
  });
  return {
    [`${name} by name on unknown values, where a third argument follows`]:
      refused(
        `(s: ${subject}, c: ${callback}, index: number) => ${output}`,
        `(s, c) => ${name}(s, c)`,
      ),
    [`${name} by name with a callback on unknown values and an index`]: refused(
      `(c: ${callback}, index: number) => (s: ${known}) => ${output}`,
      `c => ${name}(c)`,
    ),
  };
};

/** Checks the programs of one module. */
export const checkModule = ({
  name,
  header,
  functions,
  reducers,
  unknowns,
}) => {
  const programs = functions.map(programsFor);
  checkPrograms({
    name,
    header,
    accepted: Object.assign({}, ...programs.map(({ accepted }) => accepted)),
    rejected: Object.assign(
      {},
      ...programs.map(({ rejected }) => rejected),
      ...reducers.map(reducePrograms),
      ...unknowns.map(unknownPrograms),
    ),
  });
};
