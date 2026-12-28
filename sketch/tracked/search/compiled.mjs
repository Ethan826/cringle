// Shared by the two type searches. Asks TypeScript which of many generated lines
// compile, then loads the generated file so that those can run.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import ts from "typescript";

const here = fileURLToPath(new URL("..", import.meta.url));
const [, script, libraryText = here, partText] = process.argv;
/** The library to test. Another folder may be given, such as an old version. */
export const library = resolve(libraryText);
const parts = 4;

const runPart = part =>
  new Promise(done => {
    const options = { stdio: ["ignore", "inherit", "inherit"] };
    const args = [script, library, String(part)];
    spawn(process.execPath, args, options).on("close", done);
  });
// Checking the types takes most of the time, so four processes share it.
if (partText === undefined) {
  const indexes = Array.from({ length: parts }, (_, index) => index);
  const codes = await Promise.all(indexes.map(runPart));
  process.exit(codes.every(code => code === 0) ? 0 : 1);
}
const part = Number(partText);
/** The items that this process checks. */
export const mine = items => items.filter((_, index) => index % parts === part);

const fromLibrary = path => pathToFileURL(join(library, path)).href;
export const load = path => import(fromLibrary(path));

const options = {
  strict: true,
  noEmit: true,
  allowImportingTsExtensions: true,
  target: ts.ScriptTarget.ES2024,
  module: ts.ModuleKind.NodeNext,
  moduleResolution: ts.ModuleResolutionKind.NodeNext,
  exactOptionalPropertyTypes: true,
  noUncheckedIndexedAccess: false,
  types: [],
};
const linesOf = sections => Object.entries(sections);
const listed = ([name, lines]) =>
  `export const ${name} = [\n${lines.map(line => `${line},`).join("\n")}\n];\n`;

// Every item is one line, so a diagnostic's line says which item it is in.
const linesWithErrors = source => {
  const file = join(here, "search", "generated.ts");
  const host = ts.createCompilerHost(options);
  const { fileExists, getSourceFile } = host;
  host.fileExists = path => path === file || fileExists(path);
  host.getSourceFile = (path, target) =>
    path === file
      ? ts.createSourceFile(path, source, target)
      : getSourceFile(path, target);
  const program = ts.createProgram([file], options, host);
  const generated = program.getSourceFile(file);
  assert.deepEqual(program.getSyntacticDiagnostics(generated), []);
  const lineOf = ({ start }) =>
    generated.getLineAndCharacterOfPosition(start).line;
  return new Set(program.getSemanticDiagnostics(generated).map(lineOf));
};

const loadSource = async source => {
  const directory = mkdtempSync(join(tmpdir(), "cringle-types-"));
  try {
    const compilerOptions = { ...options, noEmit: false };
    const { outputText } = ts.transpileModule(source, { compilerOptions });
    const output = join(directory, "generated.mjs");
    writeFileSync(output, outputText);
    return await import(pathToFileURL(output).href);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
};

/**
 * Gives, for each named section of lines, the loaded value of every line that
 * compiles and undefined for the others. The header has to compile.
 */
export const compile = async (headerFor, sections) => {
  const body = linesOf(sections).map(listed).join("");
  const header = headerFor(path => join(library, path));
  const bad = linesWithErrors(header + body);
  let line = header.split("\n").length - 1;
  for (let at = 0; at < line; at++)
    assert.ok(!bad.has(at), `line ${at + 1} of the header does not compile`);
  const loaded = await loadSource(headerFor(fromLibrary) + body);
  return Object.fromEntries(
    linesOf(sections).map(([name, lines]) => {
      const first = line + 1;
      line = first + lines.length + 1;
      const values = lines.map((_, index) =>
        bad.has(first + index) ? undefined : loaded[name][index],
      );
      return [name, values];
    }),
  );
};

/** Lines that give a value each type it might have. */
export const valueLines = (types, values) =>
  Object.entries(types).flatMap(([name, type]) =>
    values.map(value => ({
      name,
      value,
      line: `() => { const value = ${value}; const typed: ${type} = value; return typed; }`,
    })),
  );
/** Looks up the values that TypeScript lets into a type. */
export const valuesFor = (lines, makers) => name =>
  lines.flatMap((line, index) =>
    line.name === name && makers[index]
      ? [{ text: line.value, value: makers[index]() }]
      : [],
  );

/** Prints the outcome of one part and sets its exit code. */
export const conclude = (title, { programs, runs, compiled, falseClaims }) => {
  console.log(
    `${title} ${part + 1}/${parts}: ${programs} programs, ${runs} runs of those that compile`,
  );
  console.log("compiled:", JSON.stringify(compiled));
  console.log(`${falseClaims.length} false types`);
  const groups = Map.groupBy(falseClaims, ({ group }) => group);
  for (const [group, [{ example }]] of [...groups].slice(0, 12))
    console.log(`  ${group}: ${example}`);
  // A part that accepts nothing has checked nothing.
  process.exitCode = falseClaims.length || !runs ? 1 : 0;
};
