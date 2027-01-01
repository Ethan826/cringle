// The types of map and flatMap in src/result.ts. Each case is a small
// program given to the compiler with the options of src/tsconfig.json,
// through the helpers in test/programs.mjs, and starts with the lines in
// test/result-header.mjs. A program that must compile has no diagnostic. A
// program that must fail has exactly the diagnostic expected, and a
// corrected twin that compiles. Runs under `bun test` and `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "map has exact types in both styles": [
    "const a = map(result, n => String(n));",
    'export const b: Equal<typeof a, Result<string, "a">> = true;',
    "const c = map((n: number) => String(n));",
    "const d = c(result);",
    'export const e: Equal<typeof d, Result<string, "a">> = true;',
    "const f = c(checked);",
    "export const g: Equal<typeof f, Result<string, Low | High>> = true;",
    "const h = pipe(result, map(n => String(n)));",
    'export const i: Equal<typeof h, Result<string, "a">> = true;',
  ],
  "a one-argument map that stands alone keeps the error type": [
    "const a = map((n: number) => [n]);",
    "const b = a(checked);",
    "export const c: Equal<typeof b, Result<number[], Low | High>> = true;",
    "const d = map(() => 1);",
    "const e = d(result);",
    'export const f: Equal<typeof e, Result<number, "a">> = true;',
    "const g = d(checked);",
    "export const h: Equal<typeof g, Result<number, Low | High>> = true;",
  ],
  "map takes a union of results in both styles": [
    "const a = map(checked, n => {",
    "  const k: Equal<typeof n, number> = true;",
    "  return k;",
    "});",
    "export const b: Equal<typeof a, Result<true, Low | High>> = true;",
    "const c = pipe(checked, map(n => {",
    "  const k: Equal<typeof n, number> = true;",
    "  return k;",
    "}));",
    "export const d: Equal<typeof c, Result<true, Low | High>> = true;",
    "type Lists = Result<(string | number)[], never>;",
    "const e = map(choice, x => [x]);",
    "export const f: Equal<typeof e, Lists> = true;",
    "const g = pipe(choice, map(x => [x]));",
    "export const h: Equal<typeof g, Lists> = true;",
  ],
  "map works in a pipe with an annotated input and in Array map": [
    "const a = pipe(result, map((n: number) => [n]));",
    'export const b: Equal<typeof a, Result<number[], "a">> = true;',
    "const c = [result, result].map(map(n => n));",
    'export const d: Equal<typeof c, Result<number, "a">[]> = true;',
  ],
  "map keeps generic types in both styles": [
    "export const direct = <T, D>(x: Result<T, D>): Result<T[], D> =>",
    "  map(x, t => [t]);",
    "export const piped = <T, D>(x: Result<T, D>): Result<T[], D> =>",
    "  pipe(x, map(t => [t]));",
  ],
  "the input of a map callback is exactly number in both styles": [
    "map(result, n => {",
    "  const direct: Equal<typeof n, number> = true;",
    "  return direct;",
    "});",
    "pipe(result, map(n => {",
    "  const piped: Equal<typeof n, number> = true;",
    "  return piped;",
    "}));",
  ],
  "flatMap has exact types in both styles": [
    "const a = flatMap(result, n => succeed(String(n)));",
    'export const b: Equal<typeof a, Result<string, "a">> = true;',
    "const c = flatMap((n: number) => succeed(String(n)));",
    "const d = c(result);",
    'export const e: Equal<typeof d, Result<string, "a">> = true;',
    "const f = c(checked);",
    "export const g: Equal<typeof f, Result<string, Low | High>> = true;",
    "const h = pipe(result, flatMap(n => succeed(String(n))));",
    'export const i: Equal<typeof h, Result<string, "a">> = true;',
  ],
  "flatMap lists two tagged errors of the next step in both styles": [
    'type All = Result<number, "a" | Low | High>;',
    "const a = flatMap(result, check);",
    "export const b: Equal<typeof a, All> = true;",
    "const c = pipe(result, flatMap(check));",
    "export const d: Equal<typeof c, All> = true;",
    "const e = flatMap(check);",
    "const f = e(result);",
    "export const g: Equal<typeof f, All> = true;",
  ],
  "flatMap takes a union of results in both styles": [
    "const a = flatMap(checked, check);",
    "export const b: Equal<typeof a, Result<number, Low | High>> = true;",
    "const c = pipe(checked, flatMap(n => check(n)));",
    "export const d: Equal<typeof c, Result<number, Low | High>> = true;",
  ],
  "flatMap takes a next step with failures of two types": [
    'const a = flatMap(result, n => n > 0 ? fail(42) : fail("c"));',
    'export const b: Equal<typeof a, Result<never, "a" | 42 | "c">> = true;',
    'const c = pipe(result, flatMap(n => n > 0 ? fail(42) : fail("c")));',
    'export const d: Equal<typeof c, Result<never, "a" | 42 | "c">> = true;',
  ],
  "flatMap takes a next step with successes of two types": [
    'type Both = Result<number | string, "a">;',
    'const a = flatMap(result, n => n > 0 ? succeed(1) : succeed("c"));',
    "export const b: Equal<typeof a, Both> = true;",
    'const c = pipe(result, flatMap(n => n > 0 ? succeed(1) : succeed("c")));',
    "export const d: Equal<typeof c, Both> = true;",
  ],
  "a next step that always throws adds no value and no error": [
    "const a = flatMap(result, boom);",
    'export const b: Equal<typeof a, Result<never, "a">> = true;',
    "const c = pipe(result, flatMap(boom));",
    'export const d: Equal<typeof c, Result<never, "a">> = true;',
  ],
  "flatMap keeps generic types in both styles": [
    "type Next<T, D> = (t: T) => Result<T, D>;",
    "export const direct = <T, D>(x: Result<T, D>, f: Next<T, D>) => {",
    "  const y: Result<T, D> = flatMap(x, f);",
    "  return y;",
    "};",
    "export const piped = <T, D>(x: Result<T, D>, f: Next<T, D>) => {",
    "  const y: Result<T, D> = pipe(x, flatMap(f));",
    "  return y;",
    "};",
  ],
  "flatMap lists the errors of both steps in both styles": [
    'const next = (n: number) => n > 0 ? succeed(String(n)) : fail("b");',
    'type Both = Result<string, "a" | "b">;',
    "const a = flatMap(result, next);",
    "export const b: Equal<typeof a, Both> = true;",
    "const c = pipe(result, flatMap(next));",
    "export const d: Equal<typeof c, Both> = true;",
    "const e = flatMap(next);",
    "const f = e(result);",
    "export const g: Equal<typeof f, Both> = true;",
    "const h = e(checked);",
    'type More = Result<string, Low | High | "b">;',
    "export const i: Equal<typeof h, More> = true;",
  ],
  "flatMap gives one error type when both steps share it": [
    'const next = (n: number) => n > 0 ? succeed(String(n)) : fail("a");',
    "const a = flatMap(result, next);",
    'export const b: Equal<typeof a, Result<string, "a">> = true;',
    "const c = pipe(result, flatMap(next));",
    'export const d: Equal<typeof c, Result<string, "a">> = true;',
  ],
  "the input of a flatMap callback is exactly number in both styles": [
    "flatMap(result, n => {",
    "  const direct: Equal<typeof n, number> = true;",
    "  return succeed(direct);",
    "});",
    "pipe(result, flatMap(n => {",
    "  const piped: Equal<typeof n, number> = true;",
    "  return succeed(piped);",
    "}));",
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "a flatMap callback cannot return a plain value": {
    code: 2769,
    wrong: ["export const next = flatMap(result, n => n + 1);"],
    right: ["export const next = flatMap(result, n => succeed(n + 1));"],
  },
  "a one-argument flatMap callback cannot return a plain value": {
    code: 2345,
    wrong: ["export const next = flatMap((n: number) => n + 1);"],
    right: ["export const next = flatMap((n: number) => succeed(n + 1));"],
  },
  "a one-argument map refuses a result of another value type": {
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
