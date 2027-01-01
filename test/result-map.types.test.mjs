// The types of map and flatMap in src/data/result.ts. Each case is a small
// program given to the compiler with the options of src/tsconfig.json,
// through the helpers in test/programs.mjs, and starts with the lines in
// test/result-header.mjs. A program that must compile has no diagnostic. A
// program that must fail has exactly the diagnostic expected, and a
// corrected twin that compiles. Runs under `bun test` and `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "map has exact types in a pipe and as a saved step": [
    "const a = pipe(result, map(n => String(n)));",
    'export const b: Equal<typeof a, Result<string, "a">> = true;',
    "const saved = map((n: number) => String(n));",
    "const c = saved(result);",
    'export const d: Equal<typeof c, Result<string, "a">> = true;',
    "const e = saved(checked);",
    "export const f: Equal<typeof e, Result<string, Low | High>> = true;",
    "const g = pipe(checked, saved);",
    "export const h: Equal<typeof g, Result<string, Low | High>> = true;",
  ],
  "a saved map keeps the error type of each subject": [
    "const a = map(() => 1);",
    "const b = a(result);",
    'export const c: Equal<typeof b, Result<number, "a">> = true;',
    "const d = a(checked);",
    "export const e: Equal<typeof d, Result<number, Low | High>> = true;",
  ],
  "map takes a union of results in a pipe": [
    "const a = pipe(checked, map(n => {",
    "  const k: Equal<typeof n, number> = true;",
    "  return k;",
    "}));",
    "export const b: Equal<typeof a, Result<true, Low | High>> = true;",
    "type Lists = Result<(string | number)[], never>;",
    "const c = pipe(choice, map(x => [x]));",
    "export const d: Equal<typeof c, Lists> = true;",
  ],
  "map works with a written input in a pipe and in Array map": [
    "const a = pipe(result, map((n: number) => [n]));",
    'export const b: Equal<typeof a, Result<number[], "a">> = true;',
    "const c = [result, result].map(map(n => n));",
    'export const d: Equal<typeof c, Result<number, "a">[]> = true;',
  ],
  "map keeps generic types in a pipe": [
    "export const a = <T, D>(x: Result<T, D>): Result<T[], D> =>",
    "  pipe(x, map(t => [t]));",
  ],
  "flatMap has exact types in a pipe and as a saved step": [
    "const a = pipe(result, flatMap(n => succeed(String(n))));",
    'export const b: Equal<typeof a, Result<string, "a">> = true;',
    "const saved = flatMap((n: number) => succeed(String(n)));",
    "const c = saved(result);",
    'export const d: Equal<typeof c, Result<string, "a">> = true;',
    "const e = saved(checked);",
    "export const f: Equal<typeof e, Result<string, Low | High>> = true;",
    "const g = pipe(checked, saved);",
    "export const h: Equal<typeof g, Result<string, Low | High>> = true;",
  ],
  "flatMap lists two tagged errors of the next step": [
    'type All = Result<number, "a" | Low | High>;',
    "const a = pipe(result, flatMap(check));",
    "export const b: Equal<typeof a, All> = true;",
    "const c = flatMap(check)(result);",
    "export const d: Equal<typeof c, All> = true;",
  ],
  "flatMap takes a union of results in a pipe": [
    "const a = pipe(checked, flatMap(check));",
    "export const b: Equal<typeof a, Result<number, Low | High>> = true;",
    "const c = pipe(checked, flatMap(n => check(n)));",
    "export const d: Equal<typeof c, Result<number, Low | High>> = true;",
  ],
  "flatMap takes a next step with failures of two types": [
    'const a = pipe(result, flatMap(n => n > 0 ? fail(42) : fail("c")));',
    'export const b: Equal<typeof a, Result<never, "a" | 42 | "c">> = true;',
  ],
  "flatMap takes a next step with successes of two types": [
    'type Both = Result<number | string, "a">;',
    'const a = pipe(result, flatMap(n => n > 0 ? succeed(1) : succeed("c")));',
    "export const b: Equal<typeof a, Both> = true;",
  ],
  "a next step that always throws adds no value and no error": [
    "const a = pipe(result, flatMap(boom));",
    'export const b: Equal<typeof a, Result<never, "a">> = true;',
    "const c = flatMap(boom)(result);",
    'export const d: Equal<typeof c, Result<never, "a">> = true;',
  ],
  "flatMap keeps generic types in a pipe": [
    "type Next<T, D> = (t: T) => Result<T, D>;",
    "export const a = <T, D>(x: Result<T, D>, f: Next<T, D>) => {",
    "  const y: Result<T, D> = pipe(x, flatMap(f));",
    "  return y;",
    "};",
  ],
  "flatMap lists the errors of both steps": [
    'const next = (n: number) => n > 0 ? succeed(String(n)) : fail("b");',
    'type Both = Result<string, "a" | "b">;',
    "const a = pipe(result, flatMap(next));",
    "export const b: Equal<typeof a, Both> = true;",
    "const saved = flatMap(next);",
    "const c = saved(result);",
    "export const d: Equal<typeof c, Both> = true;",
    "const e = saved(checked);",
    'type More = Result<string, Low | High | "b">;',
    "export const f: Equal<typeof e, More> = true;",
  ],
  "flatMap gives one error type when both steps share it": [
    'const next = (n: number) => n > 0 ? succeed(String(n)) : fail("a");',
    "const a = pipe(result, flatMap(next));",
    'export const b: Equal<typeof a, Result<string, "a">> = true;',
  ],
  "the input of a flatMap callback in a pipe is exactly number": [
    "pipe(result, flatMap(n => {",
    "  const k: Equal<typeof n, number> = true;",
    "  return succeed(k);",
    "}));",
  ],
  "a saved step from a generic function may give unknown": [
    "const a = flatMap(succeed)(result);",
    'export const b: Equal<typeof a, Result<unknown, "a">> = true;',
    "const c = pipe(succeed(1), flatMap(succeed));",
    "export const d: Equal<typeof c, Result<number, never>> = true;",
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "map cannot be called directly": {
    code: 2554,
    wrong: ["export const wrong = map(result, show);"],
    right: ["export const wrong = pipe(result, map(show));"],
  },
  "flatMap cannot be called directly": {
    code: 2554,
    wrong: ["export const wrong = flatMap(result, small);"],
    right: ["export const wrong = pipe(result, flatMap(small));"],
  },
  "map cannot be passed to reduce by name": {
    code: 2769,
    wrong: [
      "const steps = [(n: number) => n + 1, (n: number) => n * 2];",
      "export const wrong = steps.reduce(map, succeed(1));",
    ],
    right: [
      "const steps = [(n: number) => n + 1, (n: number) => n * 2];",
      "export const wrong = steps.reduce(",
      "  (before: Result<number, never>, step) => pipe(before, map(step)),",
      "  succeed(1),",
      ");",
    ],
    line: 2,
  },
  "map refuses an option": {
    code: 2345,
    wrong: ["export const wrong = pipe(option, map(show));"],
    right: ["export const wrong = pipe(result, map(show));"],
  },
  "a flatMap callback in a pipe cannot return a plain value": {
    code: 2769,
    wrong: ["export const next = pipe(result, flatMap(n => n + 1));"],
    right: ["export const next = pipe(result, flatMap(n => succeed(n + 1)));"],
  },
  "a saved flatMap callback cannot return a plain value": {
    code: 2769,
    wrong: ["export const next = flatMap((n: number) => n + 1);"],
    right: ["export const next = flatMap((n: number) => succeed(n + 1));"],
  },
  "a saved map refuses a result of another value type": {
    code: 2345,
    wrong: ["export const wrong = map((s: string) => s)(result);"],
    right: ["export const wrong = map((n: number) => n)(result);"],
  },
  "a map in a pipe refuses a result of another value type": {
    code: 2345,
    wrong: ["export const wrong = pipe(result, map((s: string) => s));"],
    right: ["export const wrong = pipe(result, map((n: number) => n));"],
  },
};

checkPrograms({ name: "result-map", header, accepted, rejected });
