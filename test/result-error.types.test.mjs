// The types of mapError and fromOption in src/result.ts. Each case is a
// small program given to the compiler with the options of
// src/tsconfig.json, through the helpers in test/programs.mjs, and starts
// with the lines in test/result-header.mjs. A program that must compile has
// no diagnostic. Runs under `bun test` and `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "mapError has exact types in both styles": [
    'const a = mapError(result, () => "b");',
    'export const b: Equal<typeof a, Result<number, "b">> = true;',
    'const c = mapError((e: "a") => "b");',
    "const d = c(result);",
    'export const e: Equal<typeof d, Result<number, "b">> = true;',
    'const f = c(flag ? fail("a") : succeed("x"));',
    'export const g: Equal<typeof f, Result<string, "b">> = true;',
    'const h = pipe(result, mapError(() => "b"));',
    'export const i: Equal<typeof h, Result<number, "b">> = true;',
  ],
  "a one-argument mapError with a written input keeps an exact error": [
    'const step = mapError((e: "a") => "Other");',
    "const a = step(result);",
    'export const b: Equal<typeof a, Result<number, "Other">> = true;',
    'const c = step(flag ? fail("a") : succeed("x"));',
    'export const d: Equal<typeof c, Result<string, "Other">> = true;',
    'const made = mapError((e: "a") => ({ kind: "b", count: 1 }));',
    "const e = made(result);",
    "export const f: Equal<typeof e, Result<number, Exact>> = true;",
    'const g = made(flag ? fail("a") : succeed("x"));',
    "export const h: Equal<typeof g, Result<string, Exact>> = true;",
  ],
  "mapError takes a union of results in both styles": [
    "const a = mapError(checked, e => {",
    "  const k: Equal<typeof e, Low | High> = true;",
    "  void k;",
    "  return e._tag;",
    "});",
    'type Tags = Result<number, "Low" | "High">;',
    "export const b: Equal<typeof a, Tags> = true;",
    "const c = pipe(checked, mapError(e => e._tag));",
    "export const d: Equal<typeof c, Tags> = true;",
    "const e = mapError((e: Low | High) => e._tag);",
    "const f = e(checked);",
    "export const g: Equal<typeof f, Tags> = true;",
  ],
  "mapError keeps generic types in a pipe": [
    "export const piped = <T, D>(x: Result<T, D>): Result<T, D[]> =>",
    "  pipe(x, mapError((d: D): D[] => [d]));",
  ],
  "mapError keeps a literal, an exact object and a string": [
    'const a = mapError(result, () => ({ kind: "b", count: 1 }));',
    "export const b: Equal<typeof a, Result<number, Exact>> = true;",
    'const c = pipe(result, mapError(() => ({ kind: "b", count: 1 })));',
    "export const d: Equal<typeof c, Result<number, Exact>> = true;",
    "const e = mapError(result, () => text);",
    "export const f: Equal<typeof e, Result<number, string>> = true;",
    "const g = pipe(result, mapError(() => text));",
    "export const h: Equal<typeof g, Result<number, string>> = true;",
  ],
  "the input of a mapError callback is exact in both styles": [
    "mapError(result, e => {",
    '  const direct: Equal<typeof e, "a"> = true;',
    "  return direct;",
    "});",
    "pipe(result, mapError(e => {",
    '  const piped: Equal<typeof e, "a"> = true;',
    "  return piped;",
    "}));",
  ],
  "fromOption has exact types in both styles": [
    'const a = fromOption(option, () => "b");',
    'export const b: Equal<typeof a, Result<number, "b">> = true;',
    'const c = fromOption(() => "b");',
    "const d = c(option);",
    'export const e: Equal<typeof d, Result<number, "b">> = true;',
    "const f = c(some(text));",
    'export const g: Equal<typeof f, Result<string, "b">> = true;',
    'const h = pipe(option, fromOption(() => "b"));',
    'export const i: Equal<typeof h, Result<number, "b">> = true;',
  ],
  "fromOption takes a union of options in both styles": [
    'const a = fromOption(either, () => "none");',
    'type Both = Result<string | number, "none">;',
    "export const b: Equal<typeof a, Both> = true;",
    'const c = pipe(either, fromOption(() => "none"));',
    "export const d: Equal<typeof c, Both> = true;",
  ],
  "fromOption keeps a literal, an exact object and a string": [
    'const a = fromOption(option, () => ({ kind: "b", count: 1 }));',
    "export const b: Equal<typeof a, Result<number, Exact>> = true;",
    'const c = pipe(option, fromOption(() => ({ kind: "b", count: 1 })));',
    "export const d: Equal<typeof c, Result<number, Exact>> = true;",
    "const e = fromOption(option, () => text);",
    "export const f: Equal<typeof e, Result<number, string>> = true;",
    "const g = pipe(option, fromOption(() => text));",
    "export const h: Equal<typeof g, Result<number, string>> = true;",
  ],
  "onNone takes no argument in both styles": [
    "fromOption(option, (...none) => {",
    "  const direct: Equal<typeof none, []> = true;",
    "  return direct;",
    "});",
    "pipe(option, fromOption((...none) => {",
    "  const piped: Equal<typeof none, []> = true;",
    "  return piped;",
    "}));",
  ],
};

checkPrograms({ name: "result-error", header, accepted, rejected: {} });
