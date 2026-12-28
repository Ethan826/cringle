// The types of the constructors, the predicates and match in src/result.ts.
// Each case is a small program given to the compiler with the options of
// src/tsconfig.json, through the helpers in test/programs.mjs, and starts
// with the lines in test/result-header.mjs. A program that must compile has
// no diagnostic. A program that must fail has exactly the diagnostic
// expected, and a corrected twin that compiles. Runs under `bun test` and
// `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "the equality helper accepts the same type": [
    'export const same: Equal<Result<number, "a">, Ok | Bad> = true;',
  ],
  "succeed and fail have exact types": [
    "type Succeed = <A>(value: A) => Result<A, never>;",
    "export const a: Equal<typeof succeed, Succeed> = true;",
    "type Fail = <const E>(error: E) => Result<never, E>;",
    "export const b: Equal<typeof fail, Fail> = true;",
    "const c = succeed(1);",
    "export const d: Equal<typeof c, Result<number, never>> = true;",
  ],
  "fail keeps a literal, an exact object and a string": [
    'const a = fail("BadCount");',
    'export const b: Equal<typeof a, Result<never, "BadCount">> = true;',
    'const c = fail({ kind: "b", count: 1 });',
    "export const d: Equal<typeof c, Result<never, Exact>> = true;",
    "const e = fail(text);",
    "export const f: Equal<typeof e, Result<never, string>> = true;",
  ],
  "isSuccess narrows a union of results in both branches": [
    "if (isSuccess(checked)) {",
    "  const a: Equal<typeof checked.value, number> = true;",
    "} else {",
    "  const b: Equal<typeof checked.error, Low | High> = true;",
    "}",
    "if (isSuccess(choice)) {",
    "  const c: Equal<typeof choice.value, string | number> = true;",
    "}",
  ],
  "isFailure narrows a union of results in both branches": [
    "if (isFailure(checked)) {",
    "  const a: Equal<typeof checked.error, Low | High> = true;",
    "} else {",
    "  const b: Equal<typeof checked.value, number> = true;",
    "}",
    "if (isFailure(choice)) {",
    "  const c: Equal<typeof choice.error, never> = true;",
    "} else {",
    "  const d: Equal<typeof choice.value, string | number> = true;",
    "}",
  ],
  "the predicates narrow a result with generic types": [
    "export const value = <T, D>(x: Result<T, D>): T | undefined =>",
    "  isSuccess(x) ? x.value : undefined;",
    "export const error = <T, D>(x: Result<T, D>): D | undefined =>",
    "  isFailure(x) ? x.error : undefined;",
  ],
  "isSuccess and isFailure narrow both branches": [
    "if (isSuccess(result)) {",
    "  const a: Equal<typeof result, Ok> = true;",
    "} else {",
    "  const b: Equal<typeof result, Bad> = true;",
    "}",
    "if (isFailure(result)) {",
    "  const c: Equal<typeof result, Bad> = true;",
    "} else {",
    "  const d: Equal<typeof result, Ok> = true;",
    "}",
  ],
  "match has exact types in both styles": [
    "const a = match(result, { onFailure: () => 0, onSuccess: n => n });",
    "export const b: Equal<typeof a, number> = true;",
    'const c = match(result, { onFailure: () => "", onSuccess: n => n });',
    "export const d: Equal<typeof c, string | number> = true;",
    "const e = match({",
    '  onFailure: (e: "a") => "",',
    "  onSuccess: (n: number) => n,",
    "});",
    "const f = e(result);",
    "export const g: Equal<typeof f, string | number> = true;",
    'const h = e(fail("a"));',
    "export const i: Equal<typeof h, string | number> = true;",
    "const j = pipe(",
    "  result,",
    '  match({ onFailure: () => "", onSuccess: n => n }),',
    ");",
    "export const k: Equal<typeof j, string | number> = true;",
  ],
  "match takes a union of results in both styles": [
    "const a = match(checked, { onFailure: e => e._tag, onSuccess: n => n });",
    'export const b: Equal<typeof a, number | "Low" | "High"> = true;',
    "const c = pipe(",
    "  checked,",
    "  match({ onFailure: e => e._tag, onSuccess: n => n }),",
    ");",
    'export const d: Equal<typeof c, number | "Low" | "High"> = true;',
    "const e = match({",
    "  onFailure: (e: Low | High) => e._tag,",
    "  onSuccess: (n: number) => n,",
    "});",
    "const f = e(checked);",
    'export const g: Equal<typeof f, number | "Low" | "High"> = true;',
  ],
  "the inputs of the match cases are exact in both styles": [
    "match(result, {",
    "  onFailure: e => {",
    '    const direct: Equal<typeof e, "a"> = true;',
    "    return direct;",
    "  },",
    "  onSuccess: n => {",
    "    const direct: Equal<typeof n, number> = true;",
    "    return direct;",
    "  },",
    "});",
    "pipe(result, match({",
    "  onFailure: e => {",
    '    const piped: Equal<typeof e, "a"> = true;',
    "    return piped;",
    "  },",
    "  onSuccess: n => {",
    "    const piped: Equal<typeof n, number> = true;",
    "    return piped;",
    "  },",
    "}));",
  ],
  "Result can be imported as a type": [
    'export const cases: Equal<Result<number, "a">, Ok | Bad> = true;',
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "the equality helper rejects a widened type": {
    code: 2322,
    wrong: ["export const wide: Equal<Result<number, string>, Bad> = true;"],
    right: ['export const wide: Equal<Result<number, "a">, Ok | Bad> = true;'],
  },
  "value cannot be read before isSuccess": {
    code: 2339,
    wrong: ["export const read = result.value;"],
    right: ["export const read = isSuccess(result) ? result.value : 0;"],
  },
  "error cannot be read before isFailure": {
    code: 2339,
    wrong: ["export const read = result.error;"],
    right: ["export const read = isFailure(result) ? result.error : 0;"],
  },
  "value cannot be assigned": {
    code: 2540,
    wrong: ["if (isSuccess(result)) result.value = 1;"],
    right: [
      "export let copy = 0;",
      "if (isSuccess(result)) copy = result.value;",
    ],
  },
  "error cannot be assigned": {
    code: 2540,
    wrong: ['if (isFailure(result)) result.error = "a";'],
    right: [
      'export let copy = "";',
      "if (isFailure(result)) copy = result.error;",
    ],
  },
  "a result with the wrong error type": {
    code: 2322,
    wrong: ['export const wrong: Result<number, "a"> = fail("b");'],
    right: ['export const wrong: Result<number, "a"> = fail("a");'],
  },
};

checkPrograms({ name: "result", header, accepted, rejected });
