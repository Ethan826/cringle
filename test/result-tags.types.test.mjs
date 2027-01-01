// The types of errors with a tag that a flatMap callback of src/data/result.ts
// writes, through fail, fromOption and mapError, in a pipe and as a saved
// step. Each case is a small program given to the compiler with the options
// of src/tsconfig.json, through the helpers in test/programs.mjs, and starts
// with the lines in test/result-header.mjs. Runs under `bun test` and
// `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Lines that define the start and the errors of the cases. */
const tags = [
  'type First = { _tag: "First" };',
  'type Big = { _tag: "Big"; n: number };',
  'type Neg = { _tag: "Neg"; n: number };',
  'type Missing = { _tag: "Missing"; n: number };',
  'type Small = { _tag: "Small"; e: "big" };',
  "declare const start: Result<number, First>;",
  "declare const find: (n: number) => Option<string>;",
];

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "an error written with fail keeps its tag in a pipe": [
    ...tags,
    "const a = pipe(",
    "  start,",
    '  flatMap(n => (n > 9 ? fail({ _tag: "Big", n }) : succeed(n))),',
    ");",
    "export const b: Equal<typeof a, Result<number, First | Big>> = true;",
  ],
  "an error written with fail keeps its tag as a saved step": [
    ...tags,
    "const saved = flatMap((n: number) =>",
    '  n > 9 ? fail({ _tag: "Big", n }) : succeed(n),',
    ");",
    "const a = saved(start);",
    "export const b: Equal<typeof a, Result<number, First | Big>> = true;",
    "const c = pipe(start, saved);",
    "export const d: Equal<typeof c, Result<number, First | Big>> = true;",
  ],
  "an error written with fromOption keeps its tag": [
    ...tags,
    "const a = pipe(",
    "  start,",
    "  flatMap(n =>",
    '    pipe(find(n), fromOption(() => ({ _tag: "Missing", n }))),',
    "  ),",
    ");",
    "export const b: Equal<typeof a, Result<string, First | Missing>> =",
    "  true;",
    "const saved = flatMap((n: number) =>",
    '  pipe(find(n), fromOption(() => ({ _tag: "Missing", n }))),',
    ");",
    "const c = pipe(start, saved);",
    "export const d: Equal<typeof c, Result<string, First | Missing>> =",
    "  true;",
  ],
  "an error written with mapError keeps its tag": [
    ...tags,
    "const a = pipe(",
    "  start,",
    '  flatMap(n => pipe(small(n), mapError(e => ({ _tag: "Small", e })))),',
    ");",
    "export const b: Equal<typeof a, Result<number, First | Small>> = true;",
    "const saved = flatMap((n: number) =>",
    '  pipe(small(n), mapError(e => ({ _tag: "Small", e }))),',
    ");",
    "const c = saved(start);",
    "export const d: Equal<typeof c, Result<number, First | Small>> = true;",
  ],
  "two written errors give the exact union, and a switch leaves never": [
    ...tags,
    "const a = pipe(",
    "  start,",
    "  flatMap(n =>",
    "    n > 9",
    '      ? fail({ _tag: "Big", n })',
    "      : n < 0",
    '        ? fail({ _tag: "Neg", n })',
    "        : succeed(n),",
    "  ),",
    ");",
    "type All = Result<number, First | Big | Neg>;",
    "export const b: Equal<typeof a, All> = true;",
    "export const c = (): number => {",
    "  if (isSuccess(a)) return a.value;",
    "  const error = a.error;",
    "  switch (error._tag) {",
    '    case "First":',
    "      return 0;",
    '    case "Big":',
    '    case "Neg":',
    "      return error.n;",
    "    default: {",
    "      const rest: never = error;",
    "      return rest;",
    "    }",
    "  }",
    "};",
  ],
  "a mapError step after them keeps the new tag": [
    ...tags,
    "const a = pipe(",
    "  start,",
    '  flatMap(n => (n > 9 ? fail({ _tag: "Big", n }) : succeed(n))),',
    '  mapError(e => ({ _tag: "Outer", inner: e })),',
    ");",
    'type Outer = { _tag: "Outer"; inner: First | Big };',
    "export const b: Equal<typeof a, Result<number, Outer>> = true;",
  ],
};

checkPrograms({ name: "result-tags", header, accepted, rejected: {} });
