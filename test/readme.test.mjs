// Runs the examples of the README, on Bun or on Node, and compares what they
// print with what the page shows. It also checks two claims of the page about
// types. It does not read the prose, so it cannot see a description that is
// out of date.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import ts from "typescript";

const root = new URL("../", import.meta.url);
const blocksIn = (page, language) =>
  [...page.matchAll(/^```(\w+)\n([\s\S]*?)^```$/gm)]
    .filter(([, found]) => found === language)
    .map(([, , text]) => text);
/** The runtimes print an object with other quotes, spaces and commas. */
const plain = text =>
  text.replaceAll("'", '"').replace(/\s+/g, "").replaceAll(",}", "}");

/** What the examples of a page print, when they run as one file. */
const outputOf = page => {
  const folder = mkdtempSync(join(tmpdir(), "cringle-readme-"));
  try {
    const file = join(folder, "examples.ts");
    const code = blocksIn(page, "ts").join("\n");
    writeFileSync(file, code.replaceAll("from './", `from '${root.href}`));
    const run = spawnSync(process.execPath, [file], { encoding: "utf8" });
    assert.equal(run.status, 0, run.stderr);
    return run.stdout;
  } finally {
    rmSync(folder, { recursive: true });
  }
};

const page = readFileSync(fileURLToPath(new URL("README.md", root)), "utf8");
test("readme: the page has two examples and one output", () => {
  assert.equal(blocksIn(page, "ts").length, 2);
  assert.equal(blocksIn(page, "text").length, 1);
});
test("readme: the examples print what the page shows", () => {
  const [shown] = blocksIn(page, "text");
  assert.equal(plain(outputOf(page)), plain(shown));
});

const prototype = fileURLToPath(new URL("sketch/tracked/", root));
const { config } = ts.readConfigFile(join(prototype, "tsconfig.json"), path =>
  readFileSync(path, "utf8"),
);
const { options } = ts.convertCompilerOptionsFromJson(
  config.compilerOptions,
  prototype,
);
/** Where the examples, with more code after them, do not compile. */
const errorsWith = more => {
  const path = fileURLToPath(new URL("readme-examples.ts", root));
  const text = `${blocksIn(page, "ts").join("\n")}\n${more}\n`;
  const host = ts.createCompilerHost(options);
  const { fileExists, getSourceFile } = host;
  host.fileExists = name => name === path || fileExists(name);
  host.getSourceFile = (name, target) =>
    name === path
      ? ts.createSourceFile(name, text, target)
      : getSourceFile(name, target);
  const program = ts.createProgram([path], options, host);
  return ts
    .getPreEmitDiagnostics(program)
    .map(({ start }) => text.slice(start).split("\n")[0]);
};
test("readme: the examples compile, and run takes an answered program", () => {
  assert.deepEqual(errorsWith("run(pipe(total, fixed));"), []);
});
test("readme: run refuses a program that nobody has answered", () => {
  assert.deepEqual(errorsWith("run(total);"), ["total);"]);
});
test("readme: the type of a program lists the error of a Result", () => {
  const more = [
    'import { fail } from "./sketch/do/result.ts";',
    'const stops = gen(function* () { yield* fail("BadCount"); });',
    "const end = run(stops);",
    'if (end._tag === "Failure") { const error: "BadCount" = end.error; }',
  ];
  assert.deepEqual(errorsWith(more.join("\n")), []);
  const wrong = more.with(-1, more.at(-1).replace('"BadCount"', '"Other"'));
  assert.deepEqual(errorsWith(wrong.join("\n")), [
    'error: "Other" = end.error; }',
  ]);
});
