// The types of src/data/option.ts for a union of options, such as
// Option<string> | Option<number>. Each case is a small program given to
// the compiler with the options of src/tsconfig.json, through the helpers in
// test/programs.mjs, and starts with the lines in test/option-header.mjs.
// Runs under `bun test` and `node --test`.
import { header } from "./option-header.mjs";
import { checkPrograms } from "./programs.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "match takes a union in a pipe and as a saved step": [
    "const a = pipe(either, match({ onNone: () => null, onSome: x => x }));",
    "export const b: Equal<typeof a, string | number | null> = true;",
    "const saved = match({ onNone: () => null, onSome: anyText });",
    "const c = saved(either);",
    "export const d: Equal<typeof c, string | null> = true;",
    "const e = pipe(either, saved);",
    "export const f: Equal<typeof e, string | null> = true;",
  ],
  "map takes a union in a pipe and as a saved step": [
    "const a = pipe(either, map(x => [x]));",
    "export const b: Equal<typeof a, Lists> = true;",
    "const saved = map(anyText);",
    "const c = saved(either);",
    "export const d: Equal<typeof c, Text> = true;",
    "const e = pipe(either, saved);",
    "export const f: Equal<typeof e, Text> = true;",
    "const g = map(() => 1)(either);",
    "export const h: Equal<typeof g, Option<number>> = true;",
  ],
  "flatMap takes a union in a pipe and as a saved step": [
    "const a = pipe(either, flatMap(x => some([x])));",
    "export const b: Equal<typeof a, Lists> = true;",
    "const saved = flatMap((x: string | number) => some([x]));",
    "const c = saved(either);",
    "export const d: Equal<typeof c, Lists> = true;",
    "const e = pipe(either, saved);",
    "export const f: Equal<typeof e, Lists> = true;",
  ],
  "flatMap takes a callback that returns a union": [
    "const a = pipe(option, flatMap(label));",
    "export const b: Equal<typeof a, Both> = true;",
    "const c = flatMap(label)(option);",
    "export const d: Equal<typeof c, Both> = true;",
    "type Objects = Option<{ a: number } | { b: number }>;",
    "const e =",
    "  pipe(option, flatMap(n => (flag ? some({ a: n }) : some({ b: n }))));",
    "export const f: Equal<typeof e, Objects> = true;",
    "const g = pipe(option, flatMap(flag ? half : label));",
    "export const h: Equal<typeof g, Both> = true;",
  ],
  "a union with an absent option keeps the present type": [
    "const maybe = flag ? none() : some(1);",
    "const a = pipe(maybe, map(n => [n]));",
    "export const b: Equal<typeof a, Option<number[]>> = true;",
  ],
  "a union keeps a member that is a subtype of another": [
    "type Less = { a: number };",
    "type More = { a: number; b: number };",
    "declare const two: Option<Less> | Option<More>;",
    "type Kept = Option<Less | More>;",
    "const a = pipe(two, map(x => x));",
    "export const b: Equal<typeof a, Kept> = true;",
    "const c = pipe(two, flatMap(() => two));",
    "export const d: Equal<typeof c, Kept> = true;",
  ],
  "the input of a callback in a pipe is the union of the contents": [
    "type In = string | number;",
    "pipe(either,",
    "  map(x => { const k: Equal<typeof x, In> = true; return k; }));",
    "pipe(either, flatMap(",
    "  x => { const k: Equal<typeof x, In> = true; return some(k); },",
    "));",
    "pipe(either, match({",
    "  onNone: () => true,",
    "  onSome: x => { const k: Equal<typeof x, In> = true; return k; },",
    "}));",
  ],
  "isSome and isNone narrow a union in both branches": [
    "if (isSome(either)) {",
    '  const a: Equal<(typeof either)["_tag"], "Some"> = true;',
    "  const b: Equal<typeof either.value, string | number> = true;",
    "} else {",
    '  const c: Equal<(typeof either)["_tag"], "None"> = true;',
    "}",
    "if (isNone(either)) {",
    '  const d: Equal<(typeof either)["_tag"], "None"> = true;',
    "} else {",
    '  const g: Equal<(typeof either)["_tag"], "Some"> = true;',
    "  const h: Equal<typeof either.value, string | number> = true;",
    "}",
    "const e = [either].filter(isSome).map(({ value }) => value);",
    "export const f: Equal<typeof e, (string | number)[]> = true;",
  ],
  "the predicates narrow an option written by hand where they are true": [
    // TypeScript cannot narrow one object type whose tag is a union where a
    // predicate is false, so that branch keeps the whole type.
    "type Mixed = {",
    '  readonly _tag: "Some" | "None";',
    "  readonly value: number;",
    "};",
    "declare const mixed: Mixed;",
    "const a = pipe(mixed, map(n => n));",
    "export const b: Equal<typeof a, Option<number>> = true;",
    "if (isSome(mixed)) {",
    '  const c: Equal<(typeof mixed)["_tag"], "Some"> = true;',
    "  const d: Equal<typeof mixed.value, number> = true;",
    "} else {",
    "  const e: Equal<typeof mixed, Mixed> = true;",
    "}",
    "if (isNone(mixed)) {",
    '  const f: Equal<(typeof mixed)["_tag"], "None"> = true;',
    "} else {",
    "  const g: Equal<typeof mixed, Mixed> = true;",
    "}",
  ],
  "a callback that never returns gives Option<never>": [
    "const a = pipe(option, flatMap(boom));",
    "export const b: Equal<typeof a, Option<never>> = true;",
    "const c = flatMap(boom)(option);",
    "export const d: Equal<typeof c, Option<never>> = true;",
  ],
  "type parameters go through a pipe": [
    "type Next<T> = (value: T) => Option<T>;",
    "export const a = <T>(x: Option<T>): Option<T[]> =>",
    "  pipe(x, map(t => [t]));",
    "export const b = <T>(x: Option<T>, f: Next<T>): Option<T> =>",
    "  pipe(x, flatMap(f));",
    "export const c = <T, U>(x: Option<T> | Option<U>): Option<(T | U)[]> =>",
    "  pipe(x, map(t => [t]));",
  ],
};

/** Each program that must fail, with its error and its corrected twin. */
const rejected = {
  "a map in a pipe refuses an option of another type": {
    code: 2345,
    wrong: ["export const wrong = pipe(option, map((s: string) => s));"],
    right: ["export const wrong = pipe(option, map((n: number) => n));"],
  },
  "a step for one type refuses a union": {
    code: 2345,
    wrong: ["export const wrong = map(show)(either);"],
    right: ["export const wrong = map(anyText)(either);"],
  },
  "a choice of two steps takes only what both accept": {
    code: 2345,
    line: 2,
    wrong: [
      "const step = flag ? map(anyText) : map(show);",
      'export const wrong = step(some("x"));',
    ],
    right: [
      "const step = flag ? map(anyText) : map(show);",
      "export const wrong = step(some(1));",
    ],
  },
};

checkPrograms({ name: "option-unions", header, accepted, rejected });
