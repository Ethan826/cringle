// The types of src/data/result.ts for a union of results, such as
// Result<number, "a"> | Result<string, "b">, and for a result written by
// hand. Each case is a small program given to the compiler with the options
// of src/tsconfig.json, through the helpers in test/programs.mjs, and starts
// with the lines in test/result-header.mjs. Runs under `bun test` and
// `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Lines that define the union and the results written by hand. */
const unions = [
  'declare const two: Result<number, "a"> | Result<string, "b">;',
  'type Errors = "a" | "b";',
  "type Both = {",
  '  readonly _tag: "Success" | "Failure";',
  "  readonly value: number;",
  "  readonly error: string;",
  "};",
  "declare const both: Both;",
  "declare const extra: {",
  '  readonly _tag: "Failure";',
  '  readonly error: "bad";',
  "  readonly value: 7;",
  "};",
];

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "map takes a union in a pipe and as a saved step": [
    ...unions,
    "const a = pipe(two, map(x => [x]));",
    "export const b: Equal<typeof a, Result<(string | number)[], Errors>> =",
    "  true;",
    "const saved = map((x: string | number) => [x]);",
    "const c = saved(two);",
    "export const d: Equal<typeof c, Result<(string | number)[], Errors>> =",
    "  true;",
    "const e = pipe(two, saved);",
    "export const f: Equal<typeof e, Result<(string | number)[], Errors>> =",
    "  true;",
  ],
  "flatMap takes a union in a pipe and as a saved step": [
    ...unions,
    'const a = pipe(two, flatMap(x => (flag ? succeed([x]) : fail("c"))));',
    'type Next = Result<(string | number)[], Errors | "c">;',
    "export const b: Equal<typeof a, Next> = true;",
    "const saved = flatMap((x: string | number) =>",
    '  flag ? succeed([x]) : fail("c"));',
    "const c = saved(two);",
    "export const d: Equal<typeof c, Next> = true;",
    "const e = pipe(two, saved);",
    "export const f: Equal<typeof e, Next> = true;",
  ],
  "mapError takes a union in a pipe and as a saved step": [
    ...unions,
    "const a = pipe(two, mapError(e => [e]));",
    "export const b: Equal<typeof a, Result<string | number, Errors[]>> =",
    "  true;",
    "const saved = mapError((e: Errors) => e.length);",
    "const c = saved(two);",
    "export const d: Equal<typeof c, Result<string | number, number>> = true;",
    "const e = pipe(two, saved);",
    "export const f: Equal<typeof e, Result<string | number, number>> = true;",
  ],
  "match takes a union in a pipe and as a saved step": [
    ...unions,
    "const a = pipe(two, match({ onFailure: e => [e], onSuccess: x => x }));",
    "export const b: Equal<typeof a, string | number | Errors[]> = true;",
    "const saved = match({",
    "  onFailure: (e: Errors) => [e],",
    "  onSuccess: (x: string | number) => x,",
    "});",
    "const c = saved(two);",
    "export const d: Equal<typeof c, string | number | Errors[]> = true;",
    "const e = pipe(two, saved);",
    "export const f: Equal<typeof e, string | number | Errors[]> = true;",
  ],
  "fromOption takes a union in a pipe and as a saved step": [
    'const saved = fromOption(() => "none");',
    'type Both = Result<string | number, "none">;',
    "const a = saved(either);",
    "export const b: Equal<typeof a, Both> = true;",
    "const c = pipe(either, saved);",
    "export const d: Equal<typeof c, Both> = true;",
  ],
  "the input of a callback in a pipe is the union of the contents": [
    ...unions,
    "type In = string | number;",
    "pipe(two, map(x => { const k: Equal<typeof x, In> = true; return k; }));",
    "pipe(two, flatMap(x => {",
    "  const k: Equal<typeof x, In> = true;",
    "  return succeed(k);",
    "}));",
    "pipe(two, mapError(e => {",
    "  const k: Equal<typeof e, Errors> = true;",
    "  return k;",
    "}));",
    "pipe(two, match({",
    "  onFailure: e => { const k: Equal<typeof e, Errors> = true; return k; },",
    "  onSuccess: x => { const k: Equal<typeof x, In> = true; return k; },",
    "}));",
  ],
  "isSuccess and isFailure narrow a union in both branches": [
    ...unions,
    "if (isSuccess(two)) {",
    '  const a: Equal<(typeof two)["_tag"], "Success"> = true;',
    "  const b: Equal<typeof two.value, string | number> = true;",
    "} else {",
    '  const c: Equal<(typeof two)["_tag"], "Failure"> = true;',
    "  const d: Equal<typeof two.error, Errors> = true;",
    "}",
    "if (isFailure(two)) {",
    '  const g: Equal<(typeof two)["_tag"], "Failure"> = true;',
    "  const h: Equal<typeof two.error, Errors> = true;",
    "} else {",
    '  const i: Equal<(typeof two)["_tag"], "Success"> = true;',
    "  const j: Equal<typeof two.value, string | number> = true;",
    "}",
    "const e = [two].filter(isSuccess).map(({ value }) => value);",
    "export const f: Equal<typeof e, (string | number)[]> = true;",
  ],
  "a result written by hand gives the types that its tag allows": [
    ...unions,
    "const a = pipe(both, map(n => n));",
    "export const b: Equal<typeof a, Result<number, string>> = true;",
    "const c = pipe(extra, map(n => n));",
    'export const d: Equal<typeof c, Result<never, "bad">> = true;',
    "export const e: Equal<ValueOf<typeof extra>, never> = true;",
  ],
  "the predicates narrow a result written by hand where they are true": [
    // TypeScript cannot narrow one object type whose tag is a union where a
    // predicate is false, so that branch keeps the whole type.
    ...unions,
    "if (isSuccess(both)) {",
    '  const a: Equal<(typeof both)["_tag"], "Success"> = true;',
    "  const b: Equal<typeof both.value, number> = true;",
    "} else {",
    "  const c: Equal<typeof both, Both> = true;",
    "}",
    "if (isFailure(both)) {",
    '  const d: Equal<(typeof both)["_tag"], "Failure"> = true;',
    "  const e: Equal<typeof both.error, string> = true;",
    "} else {",
    "  const f: Equal<typeof both, Both> = true;",
    "}",
  ],
  "type parameters go through a pipe": [
    "export const a = <T, D>(x: Result<T, D> | Result<string, D>) =>",
    "  pipe(x, map(t => [t]));",
    "export const b: Equal<",
    '  ReturnType<typeof a<number, "a">>,',
    '  Result<(string | number)[], "a">',
    "> = true;",
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "a saved step for one value type refuses a union": {
    code: 2345,
    wrong: [...unions, "export const wrong = map(show)(two);"],
    right: [
      ...unions,
      "export const wrong = map((x: string | number) => x)(two);",
    ],
    line: unions.length + 1,
  },
};

checkPrograms({ name: "result-unions", header, accepted, rejected });
