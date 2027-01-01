// The helpers that the type tests share. Each case is a small program given
// to the compiler with the options of src/tsconfig.json. A program that must
// compile has no diagnostic. A program that must fail has exactly the
// diagnostics expected, each with its code and line, and a corrected twin
// that compiles. This file holds no test of its own.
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

/**
 * Lines that define `Equal`, true only for two types that are the same,
 * `pipe`, which passes one value to one step, and `pipe2`, for two steps.
 */
export const helperLines = [
  "type Equal<X, Y> =",
  "  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2",
  "    ? true : false;",
  "const pipe = <A, B>(value: A, step: (value: A) => B): B =>",
  "  step(value);",
  "const pipe2 = <A, B, C>(",
  "  value: A, first: (value: A) => B, second: (value: B) => C,",
  "): C => second(first(value));",
];

/** Compiles every program at once and returns its diagnostics by path. */
const compile = programs => {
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

/**
 * Compiles the programs and adds a test for each. Each program starts with
 * `header`. `accepted` maps a fact to the lines of a program that must
 * compile. `rejected` maps a fact to `{ code, wrong, right }`, and may give
 * `line`, the line of the case where the error falls, which is 1 when left
 * out. `name` keeps the files of one test apart from those of another.
 */
export const checkPrograms = ({ name, header, accepted, rejected }) => {
  const pathOf = kind => join(root, "test", `${name}-${kind}.ts`);
  const programs = [
    ...Object.values(accepted).map((lines, index) => [
      `accepted${index}`,
      lines,
    ]),
    ...Object.values(rejected).flatMap(({ wrong, right }, index) => [
      [`wrong${index}`, wrong],
      [`right${index}`, right],
    ]),
  ].map(([kind, lines]) => ({
    path: pathOf(kind),
    text: [...header, ...lines, ""].join("\n"),
  }));
  const diagnostics = compile(programs);
  const diagnosticsFor = kind => diagnostics.get(pathOf(kind));

  test("the options of src/tsconfig.json are read without error", () => {
    assert.deepEqual(errors, []);
    assert.equal(options.strict, true);
  });

  for (const [index, fact] of Object.keys(accepted).entries())
    test(`types: ${fact}`, () => {
      assert.deepEqual(diagnosticsFor(`accepted${index}`), []);
    });

  for (const [index, [fact, { code, line = 1 }]] of Object.entries(
    rejected,
  ).entries())
    test(`types: ${fact}`, () => {
      assert.deepEqual(diagnosticsFor(`wrong${index}`), [
        { code, line: header.length + line },
      ]);
      assert.deepEqual(diagnosticsFor(`right${index}`), []);
    });
};
