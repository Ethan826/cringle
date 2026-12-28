// The types of src/option.ts. Each case is a small program given to the
// compiler with the options of src/tsconfig.json. A program that must compile
// has no diagnostic. A program that must fail has exactly the diagnostic
// expected, and a corrected twin that compiles. Runs under `bun test` and
// `node --test`.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import ts from "typescript";

const root = fileURLToPath(new URL("..", import.meta.url));
const configPath = join(root, "src", "tsconfig.json");
const { config } = ts.readConfigFile(configPath, path =>
  readFileSync(path, "utf8"),
);
const { options, errors } = ts.convertCompilerOptionsFromJson(
  config.compilerOptions,
  join(root, "src"),
);

/** The lines that every program starts with. */
const header = [
  "import {",
  "  flatMap, fromNullishOr, isNone, isSome, map, match, none, some,",
  "  type Option,",
  '} from "../src/option.ts";',
  "type Equal<X, Y> =",
  "  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2",
  "    ? true : false;",
  "const pipe = <A, B>(value: A, step: (value: A) => B): B =>",
  "  step(value);",
  "declare const option: Option<number>;",
  "declare const nullable: string | null | undefined;",
  "type Absent = Exclude<Option<number>, { readonly value: unknown }>;",
  "type Present = Extract<Option<number>, { readonly value: unknown }>;",
];
/** Line 1 of a case is the first line after the header. */
const firstLine = header.length + 1;

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "the equality helper accepts the same type": [
    "export const same: Equal<Option<number>, Option<number>> = true;",
  ],
  "the constructors have exact types": [
    "export const a: Equal<typeof none, () => Option<never>> = true;",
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
  "match has exact types in both styles": [
    "const a = match(option, { onNone: () => 0, onSome: n => n });",
    "export const b: Equal<typeof a, number> = true;",
    'const c = match(option, { onNone: () => "", onSome: n => n });',
    "export const d: Equal<typeof c, string | number> = true;",
    'const e = match({ onNone: () => "", onSome: (n: number) => n });',
    "type Piped = (option: Option<number>) => string | number;",
    "export const f: Equal<typeof e, Piped> = true;",
    'const g = pipe(option, match({ onNone: () => "", onSome: n => n }));',
    "export const h: Equal<typeof g, string | number> = true;",
  ],
  "map has exact types in both styles": [
    "const a = map(option, n => String(n));",
    "export const b: Equal<typeof a, Option<string>> = true;",
    "const c = map((n: number) => String(n));",
    "type Piped = (option: Option<number>) => Option<string>;",
    "export const d: Equal<typeof c, Piped> = true;",
    "const e = pipe(option, map(n => String(n)));",
    "export const f: Equal<typeof e, Option<string>> = true;",
  ],
  "flatMap has exact types in both styles": [
    "const a = flatMap(option, n => some(String(n)));",
    "export const b: Equal<typeof a, Option<string>> = true;",
    "const c = flatMap((n: number) => some(String(n)));",
    "type Piped = (option: Option<number>) => Option<string>;",
    "export const d: Equal<typeof c, Piped> = true;",
    "const e = pipe(option, flatMap(n => some(String(n))));",
    "export const f: Equal<typeof e, Option<string>> = true;",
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
  "a flatMap callback cannot return a plain value": {
    code: 2322,
    wrong: ["export const next = flatMap(option, n => n + 1);"],
    right: ["export const next = flatMap(option, n => some(n + 1));"],
  },
  "a one-argument flatMap callback cannot return a plain value": {
    code: 2345,
    wrong: ["export const next = flatMap((n: number) => n + 1);"],
    right: ["export const next = flatMap((n: number) => some(n + 1));"],
  },
  "an Option<string> is no Option<number>": {
    code: 2322,
    wrong: ['export const text: Option<number> = some("");'],
    right: ["export const text: Option<number> = some(0);"],
  },
};

/** Each program by file name, with the lines after the header. */
const programs = [
  ...Object.values(accepted).map((lines, index) => [`accepted${index}`, lines]),
  ...Object.values(rejected).flatMap(({ wrong, right }, index) => [
    [`wrong${index}`, wrong],
    [`right${index}`, right],
  ]),
].map(([name, lines]) => ({
  path: join(root, "test", `${name}.ts`),
  text: [...header, ...lines, ""].join("\n"),
}));

/** Compiles every program at once and returns its diagnostics by path. */
const compile = () => {
  const texts = new Map(programs.map(({ path, text }) => [path, text]));
  const host = ts.createCompilerHost(options);
  const { fileExists, getSourceFile } = host;
  host.fileExists = path => texts.has(path) || fileExists(path);
  host.getSourceFile = (path, target) =>
    texts.has(path)
      ? ts.createSourceFile(path, texts.get(path), target)
      : getSourceFile(path, target);
  const program = ts.createProgram([...texts.keys()], options, host);
  assert.deepEqual(program.getGlobalDiagnostics(), []);
  assert.deepEqual(program.getOptionsDiagnostics(), []);
  const diagnosticsOf = path => {
    const source = program.getSourceFile(path);
    return [
      ...program.getSyntacticDiagnostics(source),
      ...program.getSemanticDiagnostics(source),
    ].map(({ code, start }) => ({
      code,
      line: source.getLineAndCharacterOfPosition(start).line + 1,
    }));
  };
  return new Map([...texts.keys()].map(path => [path, diagnosticsOf(path)]));
};
const diagnostics = compile();
const diagnosticsFor = name =>
  diagnostics.get(join(root, "test", `${name}.ts`));

test("the options of src/tsconfig.json are read without error", () => {
  assert.deepEqual(errors, []);
  assert.equal(options.strict, true);
});

for (const [index, fact] of Object.keys(accepted).entries())
  test(`types: ${fact}`, () => {
    assert.deepEqual(diagnosticsFor(`accepted${index}`), []);
  });

for (const [index, [fact, { code }]] of Object.entries(rejected).entries())
  test(`types: ${fact}`, () => {
    assert.deepEqual(diagnosticsFor(`wrong${index}`), [
      { code, line: firstLine },
    ]);
    assert.deepEqual(diagnosticsFor(`right${index}`), []);
  });
