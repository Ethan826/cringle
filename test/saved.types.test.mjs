// The types of a step saved from map, flatMap, match or mapError of
// src/data/option.ts and src/data/result.ts, when its callback has a written
// input type: called, and standing in a pipe. Each case is a small program
// given to the compiler with the options of src/tsconfig.json, through the
// helpers in test/programs.mjs, and starts with the lines in
// test/steps-header.mjs. Runs under `bun test` and `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./steps-header.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "a saved Option.map has exact types": [
    "const saved = O.map((n: number) => n + 1);",
    "const a = saved(o);",
    "export const b: Equal<typeof a, O.Option<number>> = true;",
    "const c = pipe(o, saved);",
    "export const d: Equal<typeof c, O.Option<number>> = true;",
  ],
  "a saved Option.flatMap has exact types": [
    "const saved = O.flatMap((n: number) => (n > 1 ? O.some(n) : O.none()));",
    "const a = saved(o);",
    "export const b: Equal<typeof a, O.Option<number>> = true;",
    "const c = pipe(o, saved);",
    "export const d: Equal<typeof c, O.Option<number>> = true;",
    "const two = O.flatMap((n: number) =>",
    '  n > 1 ? O.some("many") : O.some(n),',
    ");",
    "const e = two(o);",
    "export const f: Equal<typeof e, O.Option<string | number>> = true;",
    "const g = pipe(o, two);",
    "export const h: Equal<typeof g, O.Option<string | number>> = true;",
    "const list = O.flatMap((v: number | string) => O.some([v]));",
    "const i = list(u);",
    "export const j: Equal<typeof i, O.Option<(string | number)[]>> = true;",
    "const k = pipe(u, list);",
    "export const l: Equal<typeof k, O.Option<(string | number)[]>> = true;",
  ],
  "a saved Option.flatMap takes a choice of two callbacks": [
    "declare const flag: boolean;",
    "const f = flag",
    "  ? (n: number) => O.some(n)",
    "  : (n: number) => O.some(String(n));",
    "const saved = O.flatMap(f);",
    "const a = saved(o);",
    "export const b: Equal<typeof a, O.Option<number | string>> = true;",
    "const c = pipe(o, saved);",
    "export const d: Equal<typeof c, O.Option<number | string>> = true;",
  ],
  "a saved Option.match has exact types": [
    "const saved = O.match({ onNone: () => 0, onSome: (n: number) => n });",
    "const a = saved(o);",
    "export const b: Equal<typeof a, number> = true;",
    "const c = pipe(o, saved);",
    "export const d: Equal<typeof c, number> = true;",
  ],
  "a saved Result.map has exact types": [
    "const saved = R.map((n: number) => n + 1);",
    "const a = saved(r);",
    'export const b: Equal<typeof a, R.Result<number, "a">> = true;',
    "const c = pipe(r, saved);",
    'export const d: Equal<typeof c, R.Result<number, "a">> = true;',
  ],
  "a saved Result.flatMap has exact types": [
    "const saved = R.flatMap((n: number) =>",
    '  n > 1 ? R.fail("big") : R.succeed(n),',
    ");",
    "const a = saved(r);",
    'export const b: Equal<typeof a, R.Result<number, "a" | "big">> = true;',
    "const c = pipe(r, saved);",
    'export const d: Equal<typeof c, R.Result<number, "a" | "big">> = true;',
  ],
  "a saved Result.flatMap takes a choice of two callbacks": [
    "declare const flag: boolean;",
    "const f = flag",
    "  ? (n: number) => R.succeed(n)",
    '  : (n: number) => R.fail("big");',
    "const saved = R.flatMap(f);",
    "const a = saved(r);",
    'export const b: Equal<typeof a, R.Result<number, "a" | "big">> = true;',
    "const c = pipe(r, saved);",
    'export const d: Equal<typeof c, R.Result<number, "a" | "big">> = true;',
    "const g = flag",
    "  ? (n: number) => R.succeed(n)",
    "  : (n: number) => R.succeed(String(n));",
    "const e = R.flatMap(g)(r);",
    'export const h: Equal<typeof e, R.Result<number | string, "a">> = true;',
  ],
  "a saved Result.match has exact types": [
    "const saved = R.match({",
    "  onFailure: (e: string) => e.length,",
    "  onSuccess: (n: number) => n,",
    "});",
    "const a = saved(r);",
    "export const b: Equal<typeof a, number> = true;",
    "const c = pipe(r, saved);",
    "export const d: Equal<typeof c, number> = true;",
  ],
  "a saved Result.mapError has exact types": [
    'const saved = R.mapError((e: "a" | "b") => e.length);',
    "const a = saved(w);",
    "export const b: Equal<typeof a, R.Result<string | number, number>> =",
    "  true;",
    "const c = pipe(r, saved);",
    "export const d: Equal<typeof c, R.Result<number, number>> = true;",
    'const tagged = R.mapError((e: string) => ({ _tag: "Out", e }));',
    "const e = tagged(r);",
    'type Out = R.Result<number, { _tag: "Out"; e: string }>;',
    "export const f: Equal<typeof e, Out> = true;",
  ],
  "a step saved inside a generic function keeps its types": [
    "const g1 = <T>(f: (a: T) => O.Option<T>) => O.flatMap(f);",
    "const a = g1((n: number) => O.some(n))(o);",
    "export const b: Equal<typeof a, O.Option<number>> = true;",
    "const g2 = <E>(f: (e: E) => string) => R.mapError(f);",
    'const c = g2((e: "a") => e)(r);',
    "export const d: Equal<typeof c, R.Result<number, string>> = true;",
    "const g3 = <T, U>(f: (a: T) => U) => O.map(f);",
    "const e = g3((n: number) => [n])(o);",
    "export const f: Equal<typeof e, O.Option<number[]>> = true;",
    "const g4 = <T, U>(f: (a: T) => U) => R.map(f);",
    "const g = g4((n: number) => [n])(r);",
    'export const h: Equal<typeof g, R.Result<number[], "a">> = true;',
    'const g5 = <T, U>(f: (a: T) => R.Result<U, "f">) => R.flatMap(f);',
    "const i = g5((n: number) => R.succeed([n]))(r);",
    'export const j: Equal<typeof i, R.Result<number[], "a" | "f">> = true;',
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "a saved step refuses a subject of another type in a pipe": {
    code: 2345,
    wrong: [
      "const saved = O.flatMap((n: number) => O.some(n));",
      'export const wrong = pipe(O.some("x"), saved);',
    ],
    right: [
      "const saved = O.flatMap((n: number) => O.some(n));",
      "export const wrong = pipe(O.some(1), saved);",
    ],
    line: 2,
  },
  "a saved mapError refuses an error of another type": {
    code: 2345,
    wrong: [
      'const saved = R.mapError((e: "a" | "b") => e.length);',
      'export const wrong = saved(R.fail("zzz"));',
    ],
    right: [
      'const saved = R.mapError((e: "a" | "b") => e.length);',
      'export const wrong = saved(R.fail("a"));',
    ],
    line: 2,
  },
};

checkPrograms({ name: "saved", header, accepted, rejected });
