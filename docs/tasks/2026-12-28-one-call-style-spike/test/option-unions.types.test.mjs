// The types of src/option.ts for a union of options, such as
// Option<string> | Option<number>. Each case is a small program given to
// the compiler with the options of src/tsconfig.json, through the helpers in
// test/programs.mjs, and starts with the lines in test/option-header.mjs.
// Runs under `bun test` and `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./option-header.mjs";

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "match takes a union of options in every form": [
    "const v0 = match(either, { onNone: () => null, onSome: x => x });",
    "export const is1: Equal<typeof v0, string | number | null> = true;",
    "const v1 = pipe(either, match({ onNone: () => null, onSome: x => x }));",
    "export const is2: Equal<typeof v1, string | number | null> = true;",
    "const v2 = match({ onNone: () => null, onSome: anyText })(either);",
    "export const is3: Equal<typeof v2, string | null> = true;",
  ],
  "map takes a union of options in every form": [
    "const v0 = map(either, x => [x]);",
    "export const is1: Equal<typeof v0, Lists> = true;",
    "const v1 = pipe(either, map(x => [x]));",
    "export const is2: Equal<typeof v1, Lists> = true;",
    "const v2 = map(anyText)(either);",
    "export const is3: Equal<typeof v2, Text> = true;",
    "const v3 = map(() => 1)(either);",
    "export const is4: Equal<typeof v3, Option<number>> = true;",
  ],
  "flatMap takes a union of options in every form": [
    "const v0 = flatMap(either, x => some([x]));",
    "export const is1: Equal<typeof v0, Lists> = true;",
    "const v1 = pipe(either, flatMap(x => some([x])));",
    "export const is2: Equal<typeof v1, Lists> = true;",
    "const v2 = flatMap((x: string | number) => some([x]))(either);",
    "export const is3: Equal<typeof v2, Lists> = true;",
  ],
  "flatMap takes a callback that returns a union in every form": [
    "const v0 = flatMap(option, label);",
    "export const is1: Equal<typeof v0, Both> = true;",
    "const v1 = pipe(option, flatMap(label));",
    "export const is2: Equal<typeof v1, Both> = true;",
    "const v2 = flatMap(label)(option);",
    "export const is3: Equal<typeof v2, Both> = true;",
    "type Objects = Option<{ a: number } | { b: number }>;",
    "const v3 =",
    "  flatMap(option, n => (flag ? some({ a: n }) : some({ b: n })));",
    "export const is4: Equal<typeof v3, Objects> = true;",
    "const v4 =",
    "  pipe(option, flatMap(n => (flag ? some({ a: n }) : some({ b: n }))));",
    "export const is5: Equal<typeof v4, Objects> = true;",
  ],
  "a union keeps a member that is a subtype of another": [
    "type Less = { a: number };",
    "type More = { a: number; b: number };",
    "declare const two: Option<Less> | Option<More>;",
    "type Kept = Option<Less | More>;",
    "const v0 = map(two, x => x);",
    "export const is1: Equal<typeof v0, Kept> = true;",
    "const v1 = pipe(two, map(x => x));",
    "export const is2: Equal<typeof v1, Kept> = true;",
    "const v2 = flatMap(two, () => two);",
    "export const is3: Equal<typeof v2, Kept> = true;",
  ],
  "the input of a callback is the union of the contents": [
    "type In = string | number;",
    "map(either, x => { const k: Equal<typeof x, In> = true; return k; });",
    "pipe(either,",
    "  map(x => { const k: Equal<typeof x, In> = true; return k; }));",
    "flatMap(either,",
    "  x => { const k: Equal<typeof x, In> = true; return some(k); });",
    "pipe(either, flatMap(",
    "  x => { const k: Equal<typeof x, In> = true; return some(k); },",
    "));",
    "match(either, {",
    "  onNone: () => true,",
    "  onSome: x => { const k: Equal<typeof x, In> = true; return k; },",
    "});",
    "pipe(either, match({",
    "  onNone: () => true,",
    "  onSome: x => { const k: Equal<typeof x, In> = true; return k; },",
    "}));",
  ],
  "isSome and isNone narrow a union in both branches": [
    "if (isSome(either)) {",
    "  const a: Equal<typeof either.value, string | number> = true;",
    "} else {",
    '  const b: Equal<(typeof either)["_tag"], "None"> = true;',
    "}",
    "if (isNone(either)) {",
    '  const c: Equal<(typeof either)["_tag"], "None"> = true;',
    "} else {",
    "  const d: Equal<typeof either.value, string | number> = true;",
    "}",
    "const v0 = [either].filter(isSome).map(({ value }) => value);",
    "export const is1: Equal<typeof v0, (string | number)[]> = true;",
  ],
  "a callback that never returns gives Option<never>": [
    "const v0 = flatMap(option, boom);",
    "export const is1: Equal<typeof v0, Option<never>> = true;",
    "const v1 = pipe(option, flatMap(boom));",
    "export const is2: Equal<typeof v1, Option<never>> = true;",
    "const v2 = flatMap(boom)(option);",
    "export const is3: Equal<typeof v2, Option<never>> = true;",
  ],
  "type parameters go through both styles": [
    "type Next<T> = (value: T) => Option<T>;",
    "export const a = <T>(x: Option<T>): Option<T[]> => map(x, t => [t]);",
    "export const b = <T>(x: Option<T>): Option<T[]> =>",
    "  pipe(x, map(t => [t]));",
    "export const c = <T>(x: Option<T>, f: Next<T>): Option<T> =>",
    "  flatMap(x, f);",
    "export const d = <T>(x: Option<T>, f: Next<T>): Option<T> =>",
    "  pipe(x, flatMap(f));",
    "export const e = <T, U>(x: Option<T> | Option<U>): Option<(T | U)[]> =>",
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
  "a saved generic step takes one option type at a time": {
    code: 2345,
    wrong: ["export const wrong = flatMap(some)(either);"],
    right: ["export const wrong = flatMap(either, some);"],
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
