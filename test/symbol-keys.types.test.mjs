// The types of an error written in a call to fail, mapError or fromOption
// whose field has a symbol as its key. Each case is a small program given to
// the compiler with the options of src/tsconfig.json, through the helpers in
// test/programs.mjs, and starts with the lines in test/result-header.mjs.
// Runs under `bun test` and `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Lines that define the key and the types of the cases. */
const keys = [
  "const key = Symbol();",
  'type Keyed = { [key]: "Invalid" };',
  'type Nested = { outer: { [key]: "Deep"; list: "x"[] } };',
  "class Marked {",
  "  private readonly secret = 1;",
  '  readonly [key] = "Invalid";',
  "}",
];

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "fail keeps the literal of a field with a symbol key": [
    ...keys,
    'const a = fail({ [key]: "Invalid" });',
    "export const b: Equal<typeof a, Result<never, Keyed>> = true;",
    'const c = fail({ outer: { [key]: "Deep", list: ["x"] } });',
    "export const d: Equal<typeof c, Result<never, Nested>> = true;",
    "const e = fail(new Marked());",
    "export const f: Equal<typeof e, Result<never, Marked>> = true;",
  ],
  "mapError keeps the literal of a field with a symbol key": [
    ...keys,
    'const a = pipe(result, mapError(() => ({ [key]: "Invalid" })));',
    "export const b: Equal<typeof a, Result<number, Keyed>> = true;",
    "const c = pipe(",
    "  result,",
    '  mapError(() => ({ outer: { [key]: "Deep", list: ["x"] } })),',
    ");",
    "export const d: Equal<typeof c, Result<number, Nested>> = true;",
    'const saved = mapError((e: "a") => ({ [key]: "Invalid" }));',
    "const e = saved(result);",
    "export const f: Equal<typeof e, Result<number, Keyed>> = true;",
    "const g = pipe(result, mapError(() => new Marked()));",
    "export const h: Equal<typeof g, Result<number, Marked>> = true;",
  ],
  "fromOption keeps the literal of a field with a symbol key": [
    ...keys,
    'const a = pipe(option, fromOption(() => ({ [key]: "Invalid" })));',
    "export const b: Equal<typeof a, Result<number, Keyed>> = true;",
    "const c = pipe(",
    "  option,",
    '  fromOption(() => ({ outer: { [key]: "Deep", list: ["x"] } })),',
    ");",
    "export const d: Equal<typeof c, Result<number, Nested>> = true;",
    'const saved = fromOption(() => ({ [key]: "Invalid" }));',
    "const e = saved(option);",
    "export const f: Equal<typeof e, Result<number, Keyed>> = true;",
    "const g = pipe(option, fromOption(() => new Marked()));",
    "export const h: Equal<typeof g, Result<number, Marked>> = true;",
  ],
};

checkPrograms({ name: "symbol-keys", header, accepted, rejected: {} });
