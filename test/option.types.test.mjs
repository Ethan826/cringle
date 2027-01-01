// The types of src/data/option.ts. Each case is a small program given to the
// compiler with the options of src/tsconfig.json, through the helpers in
// test/programs.mjs, and starts with the lines in test/option-header.mjs. A
// program that must compile has no diagnostic. A program that must fail has
// exactly the diagnostic expected, and a corrected twin that compiles. Runs
// under `bun test` and `node --test`.
import { header } from "./option-header.mjs";
import { checkPrograms } from "./programs.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "the equality helper accepts the same type": [
    "export const same: Equal<Option<number>, Option<number>> = true;",
  ],
  "the constructors have exact types": [
    "export const a: Equal<typeof none, <A = never>() => Option<A>> = true;",
    "type Some = <A>(value: A) => Option<A>;",
    "export const b: Equal<typeof some, Some> = true;",
    "const c = some(1);",
    "export const d: Equal<typeof c, Option<number>> = true;",
    "const e = fromNullishOr(nullable);",
    "export const f: Equal<typeof e, Option<string>> = true;",
    "declare const anything: unknown;",
    "const g = fromNullishOr(anything);",
    "type Known = Option<NonNullable<unknown>>;",
    "export const h: Equal<typeof g, Known> = true;",
  ],
  "none() is Option<never>, and none<number>() is Option<number>": [
    "const a = none();",
    "export const b: Equal<typeof a, Option<never>> = true;",
    "const c = none<number>();",
    "export const d: Equal<typeof c, Option<number>> = true;",
  ],
  "AnyOption and ValueOf are exported as types": [
    "export const a: Equal<AnyOption, Option<unknown>> = true;",
    "export const b: Equal<ValueOf<Option<number>>, number> = true;",
    "export const c: Equal<ValueOf<typeof either>, string | number> = true;",
    "export const d: Equal<ValueOf<Option<never>>, never> = true;",
  ],
  "match has exact types in a pipe and as a saved step": [
    "const a = pipe(option, match({ onNone: () => 0, onSome: n => n }));",
    "export const b: Equal<typeof a, number> = true;",
    'const c = pipe(option, match({ onNone: () => "", onSome: n => n }));',
    "export const d: Equal<typeof c, string | number> = true;",
    'const e = match({ onNone: () => "", onSome: (n: number) => n });',
    "type Saved = (option: Option<number>) => string | number;",
    "export const f: Equal<typeof e, Saved> = true;",
  ],
  "map has exact types in a pipe and as a saved step": [
    "const a = pipe(option, map(n => String(n)));",
    "export const b: Equal<typeof a, Option<string>> = true;",
    "const c = map((n: number) => String(n));",
    "type Saved = (option: Option<number>) => Option<string>;",
    "export const d: Equal<typeof c, Saved> = true;",
  ],
  "the input of a callback in a pipe is exactly number": [
    "pipe(option, map(n => {",
    "  const k: Equal<typeof n, number> = true;",
    "  return k;",
    "}));",
    "pipe(option, flatMap(n => {",
    "  const k: Equal<typeof n, number> = true;",
    "  return some(k);",
    "}));",
    "pipe(option, match({",
    "  onNone: () => true,",
    "  onSome: n => {",
    "    const k: Equal<typeof n, number> = true;",
    "    return k;",
    "  },",
    "}));",
  ],
  "flatMap has exact types in a pipe and as a saved step": [
    "const a = pipe(option, flatMap(n => some(String(n))));",
    "export const b: Equal<typeof a, Option<string>> = true;",
    "const c = flatMap((n: number) => some(String(n)));",
    "type Saved = (option: Option<number>) => Option<string>;",
    "export const d: Equal<typeof c, Saved> = true;",
    "const e = pipe(option, flatMap(half));",
    "export const f: Equal<typeof e, Option<number>> = true;",
  ],
  "an Option<never> goes through each step": [
    "const a = pipe(none(), map(n => [n]));",
    "export const b: Equal<typeof a, Option<never[]>> = true;",
    "const c = pipe(none(), flatMap(() => some(1)));",
    "export const d: Equal<typeof c, Option<number>> = true;",
    "const e = pipe(none(), match({ onNone: () => 0, onSome: () => 1 }));",
    "export const f: Equal<typeof e, number> = true;",
  ],
  "isSome and isNone narrow both branches": [
    "if (isSome(option)) {",
    "  const a: Equal<typeof option, Present> = true;",
    "} else {",
    "  const b: Equal<typeof option, Absent> = true;",
    "}",
    "if (isNone(option)) {",
    "  const c: Equal<typeof option, Absent> = true;",
    "} else {",
    "  const d: Equal<typeof option, Present> = true;",
    "}",
  ],
  "Option can be imported as a type": [
    "export const cases: Equal<Option<number>, Absent | Present> = true;",
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "the equality helper rejects a widened type": {
    code: 2322,
    wrong: [
      "export const wide: Equal<Option<unknown>, Option<number>> = true;",
    ],
    right: ["export const wide: Equal<Option<number>, Option<number>> = true;"],
  },
  "value cannot be read before isSome": {
    code: 2339,
    wrong: ["export const read = option.value;"],
    right: ["export const read = isSome(option) ? option.value : 0;"],
  },
  "value cannot be assigned": {
    code: 2540,
    wrong: ["if (isSome(option)) option.value = 1;"],
    right: ["export let copy = 0;", "if (isSome(option)) copy = option.value;"],
  },
  "map cannot be called directly": {
    code: 2554,
    wrong: ["export const wrong = map(option, show);"],
    right: ["export const wrong = pipe(option, map(show));"],
  },
  "flatMap cannot be called directly": {
    code: 2554,
    wrong: ["export const wrong = flatMap(option, half);"],
    right: ["export const wrong = pipe(option, flatMap(half));"],
  },
  "match cannot be called directly": {
    code: 2554,
    wrong: [
      "export const wrong = match(option, { onNone: () => 0, onSome: show });",
    ],
    right: [
      "export const wrong =",
      "  pipe(option, match({ onNone: () => 0, onSome: show }));",
    ],
  },
  "map cannot be passed to reduce by name": {
    code: 2769,
    wrong: [
      "const steps = [(n: number) => n + 1, (n: number) => n * 2];",
      "export const wrong = steps.reduce(map, some(1));",
    ],
    right: [
      "const steps = [(n: number) => n + 1, (n: number) => n * 2];",
      "export const wrong =",
      "  steps.reduce((before, step) => pipe(before, map(step)), some(1));",
    ],
    line: 2,
  },
  "map refuses a result": {
    code: 2345,
    wrong: [
      'import { succeed } from "../src/data/result.ts";',
      "export const wrong = pipe(succeed(1), map(show));",
    ],
    right: [
      'import { succeed } from "../src/data/result.ts";',
      "export const wrong = pipe(some(1), map(show));",
    ],
    line: 2,
  },
  "a flatMap callback in a pipe cannot return a plain value": {
    code: 2769,
    wrong: ["export const next = pipe(option, flatMap(n => n + 1));"],
    right: ["export const next = pipe(option, flatMap(n => some(n + 1)));"],
  },
  "a saved flatMap callback cannot return a plain value": {
    code: 2769,
    wrong: ["export const next = flatMap((n: number) => n + 1);"],
    right: ["export const next = flatMap((n: number) => some(n + 1));"],
  },
  "an Option<string> is no Option<number>": {
    code: 2322,
    wrong: ['export const text: Option<number> = some("");'],
    right: ["export const text: Option<number> = some(0);"],
  },
};

checkPrograms({ name: "option", header, accepted, rejected });
