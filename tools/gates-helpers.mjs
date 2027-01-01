// What the tests of the gates share: folders written for each case, the two
// ways to run a gate and the sources that pass. `call` runs a gate's function
// in this process. `run` starts the command, as the check does. This file
// holds no test of its own.
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { after } from "node:test";
import { fileURLToPath } from "node:url";
import { checkLayers } from "./layers.mjs";
import { checkLines } from "./lines.mjs";
import { checkTags } from "./tags.mjs";
import { checkTsdoc } from "./tsdoc.mjs";

export const root = fileURLToPath(new URL("..", import.meta.url));

/** Puts a folder named like a source file into `folder`, and returns it. */
const withInnerFolder = folder => {
  const inner = join(folder, "generated.ts");
  mkdirSync(inner);
  writeFileSync(join(inner, "README.md"), "Not a source file.\n");
  return folder;
};

/**
 * A new folder for the test file that calls this, removed after its tests,
 * and the ways to fill it. Each test file needs its own, since Bun runs them
 * all in one process.
 */
export const scratchFolders = () => {
  const scratch = mkdtempSync(join(tmpdir(), "cringle-gates-"));
  after(() => rmSync(scratch, { recursive: true, force: true }));
  let folderCount = 0;
  /**
   * Writes the files into a new folder and returns its path. A name such as
   * `data/option.ts` puts the file into a folder inside it.
   */
  const folderWith = files => {
    folderCount += 1;
    const folder = join(scratch, `case-${folderCount}`);
    mkdirSync(folder);
    for (const [name, text] of Object.entries(files)) {
      const path = join(folder, name);
      mkdirSync(dirname(path), { recursive: true });
      writeFileSync(path, text);
    }
    return folder;
  };
  const emptyFolder = () => folderWith({});
  const missingFolder = () => join(scratch, "missing");
  const folderOfFolder = () => withInnerFolder(emptyFolder());
  const goodTags = () =>
    folderWith({ "owner.ts": owner, "user.ts": cleanUser });
  const goodDocs = () => folderWith({ "clean.ts": documented });
  return {
    folderWith,
    emptyFolder,
    missingFolder,
    folderOfFolder,
    goodTags,
    goodDocs,
  };
};

/** Runs a gate as the check does, and returns its exit code and output. */
export const run = (gate, folders) => {
  const script = join(root, "tools", `${gate}.mjs`);
  const result = spawnSync(process.execPath, [script, ...folders], {
    cwd: root,
    encoding: "utf8",
  });
  return {
    status: result.status,
    stdout: result.stdout,
    stderr: result.stderr,
  };
};

const checks = {
  layers: checkLayers,
  lines: checkLines,
  tags: checkTags,
  tsdoc: checkTsdoc,
};
/** Calls a gate's function, and returns the same parts as `run`. */
export const call = (gate, folders) => checks[gate](folders);

export const failure = (gate, lines) => ({
  status: 1,
  stdout: "",
  stderr: lines.map(line => `${gate}: FAIL: ${line}\n`).join(""),
});
export const success = (gate, line) => ({
  status: 0,
  stdout: `${gate}: ${line}\n`,
  stderr: "",
});

export const owner = [
  "export type Tagged =",
  '  | { readonly _tag: "A"; readonly value: number }',
  '  | { readonly _tag: "B"; readonly value: number };',
  'export const isA = (x: Tagged) => x._tag === "A";',
  "",
].join("\n");

export const importLine = 'import { isA, type Tagged } from "./owner.ts";';
/** A type of the user's file, with a use of its own tag on each line. */
export const ownLines = [
  'type Mine = { readonly _tag: "M" };',
  'export const mine: Mine = { _tag: "M" };',
  "export const mineTag = mine._tag;",
];
const cleanUser = [
  importLine,
  "// A comment that names x._tag is no use of it.",
  'export const check = (x: Tagged) => isA(x) ? "A" : "B";',
  "",
].join("\n");

export const documented = [
  "/** A number. */",
  "export const one = (): number => 1;",
  "/** A count. */",
  "export type Count = number;",
  "/** A private name. */",
  "type Name = string;",
  "/** With no argument. */",
  "export function pick(): Name;",
  "/** With a name. */",
  "export function pick(name: Name): Name;",
  'export function pick(name: Name = "") {',
  "  return name;",
  "}",
  "/** Twice a number. */",
  "export function twice(n: number) {",
  "  return 2 * n;",
  "}",
  "",
].join("\n");
