// The types of src/result.ts where calls are nested, where a step is saved
// and used elsewhere, and where the caller declares the type of the result.
// Each case is a small program given to the compiler with the options of
// src/tsconfig.json, through the helpers in test/programs.mjs, and starts
// with the lines in test/result-header.mjs. Runs under `bun test` and
// `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "a direct call takes a direct call and a named callback": [
    "const v0 = map(flatMap(result, small), show);",
    'export const is1: Equal<typeof v0, Result<string, "a" | "big">> = true;',
    "const v1 = flatMap(map(result, n => n + 1), small);",
    'export const is2: Equal<typeof v1, Result<number, "a" | "big">> = true;',
    'const v2 = map(mapError(result, () => "z"), show);',
    'export const is3: Equal<typeof v2, Result<string, "z">> = true;',
    'const v3 = map(fromOption(option, () => "none"), show);',
    'export const is4: Equal<typeof v3, Result<string, "none">> = true;',
    "const v4 =",
    '  mapError(flatMap(result, small), (e: "a" | "big") => e.length);',
    "export const is5: Equal<typeof v4, Result<number, number>> = true;",
    'const cases = { onFailure: (e: "z") => e, onSuccess: show };',
    'const v5 = match(mapError(result, () => "z"), cases);',
    "export const is6: Equal<typeof v5, string> = true;",
  ],
  "saved steps keep both types in a pipe": [
    "const shown = map(show);",
    "const next = flatMap(small);",
    "const renamed = mapError((e: string) => [e]);",
    "const read = match({ onFailure: (e: string) => e, onSuccess: show });",
    "const v0 = pipe(result, shown);",
    'export const is1: Equal<typeof v0, Result<string, "a">> = true;',
    "const v1 = pipe2(result, next, shown);",
    'export const is2: Equal<typeof v1, Result<string, "a" | "big">> = true;',
    "const v2 = pipe2(result, renamed, shown);",
    "export const is3:",
    "  Equal<typeof v2, Result<string, readonly [string]>> = true;",
    "const v3 = pipe2(result, next, read);",
    "export const is4: Equal<typeof v3, string> = true;",
    "const v4 = pipe(checked, shown);",
    "export const is5: Equal<typeof v4, Result<string, Low | High>> = true;",
  ],
  "saved steps keep both types in Array map and in then": [
    "const shown = map(show);",
    "const next = flatMap(small);",
    'const renamed = mapError((e: "a") => "z");',
    'type Next = Result<number, "a" | "big">;',
    "const v0 = [result].map(shown);",
    'export const is1: Equal<typeof v0, Result<string, "a">[]> = true;',
    "const v1 = [result].map(next);",
    "export const is2: Equal<typeof v1, Next[]> = true;",
    "const v2 = [result].map(renamed);",
    'export const is3: Equal<typeof v2, Result<number, "z">[]> = true;',
    "const later = Promise.resolve(result);",
    "const v3 = later.then(shown);",
    'export const is4: Equal<typeof v3, Promise<Result<string, "a">>> = true;',
    "const v4 = later.then(next);",
    "export const is5: Equal<typeof v4, Promise<Next>> = true;",
    "const v5 = later.then(renamed);",
    'export const is6: Equal<typeof v5, Promise<Result<number, "z">>> = true;',
  ],
  "a saved step fits a parameter with a written type": [
    'type Input = Result<number, "a">;',
    'const useText = (step: (r: Input) => Result<string, "a">) =>',
    "  step(result);",
    'const useNext = (step: (r: Input) => Result<number, "a" | "big">) =>',
    "  step(result);",
    'const useError = (step: (r: Input) => Result<number, "z">) =>',
    "  step(result);",
    "const shown = map(show);",
    "useText(shown);",
    "useText(map(n => String(n)));",
    "const checkedStep = flatMap(small);",
    "useNext(checkedStep);",
    'const renamed = mapError((e: "a") => "z");',
    "useError(renamed);",
  ],
  "flatMap keeps a declared union of objects": [
    'type Make = (result: Result<number, "a">) => Result<Shape, "a" | "big">;',
    "export const a: Make = x =>",
    '  flatMap(x, r => succeed({ kind: "circle", r }));',
    "export const b: Make = x =>",
    '  pipe(x, flatMap(r => succeed({ kind: "circle", r })));',
    "export const c: Make = x =>",
    "  flatMap(x, r =>",
    '    (r > 0 ? succeed({ kind: "circle", r }) : fail("big")));',
    'export const d: Make = flatMap((r: number) => succeed({ kind: "dot" }));',
  ],
  "a callback without a parameter keeps a declared literal": [
    'type Make = (result: Result<number, "a">) => Result<Status, "a">;',
    'export const a: Make = x => map(x, () => "ok");',
    'export const b: Make = x => pipe(x, map(() => "ok"));',
    'export const c: Make = x => flatMap(x, () => succeed("ok"));',
    "export const d: Status =",
    '  match(result, { onFailure: () => "bad", onSuccess: () => "ok" });',
    "export const e: Status =",
    '  match(choice, { onFailure: () => "bad", onSuccess: () => "ok" });',
  ],
  "a generic callback keeps the type in a pipe": [
    "const v0 = pipe(succeed(1), flatMap(succeed));",
    "export const is1: Equal<typeof v0, Result<number, never>> = true;",
    "const v1 = pipe(result, map(box));",
    'export const is2: Equal<typeof v1, Result<number[], "a">> = true;',
    "const v2 = pipe(choice, map(box));",
    "export const is3:",
    "  Equal<typeof v2, Result<(string | number)[], never>> = true;",
  ],
  "match saved with generic cases keeps the types": [
    "const v0 = match({ onFailure: box, onSuccess: box })(result);",
    'export const is1: Equal<typeof v0, "a"[] | number[]> = true;',
  ],
  "the known limit: a generic callback loses its type in a saved step": [
    "const v0 = flatMap(succeed)(result);",
    'export const is1: Equal<typeof v0, Result<unknown, "a">> = true;',
    "const v1 = map(box)(result);",
    'export const is2: Equal<typeof v1, Result<unknown[], "a">> = true;',
    "const v2 = flatMap((n: number) => succeed(n))(result);",
    'export const is3: Equal<typeof v2, Result<number, "a">> = true;',
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "a choice of two steps takes only what both accept": {
    code: 2345,
    line: 2,
    wrong: [
      "const wide = (x: string | number) => String(x);",
      'export const wrong = (flag ? map(wide) : map(show))(succeed("x"));',
    ],
    right: [
      "const wide = (x: string | number) => String(x);",
      "export const wrong = (flag ? map(wide) : map(show))(succeed(1));",
    ],
  },
};

checkPrograms({ name: "result-steps", header, accepted, rejected });
