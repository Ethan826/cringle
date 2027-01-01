// The layers gate on the spelling of paths: the path of an import must be the
// shortest one from the importing file (ruling R9), a call of require counts
// through parentheses and type assertions (R10), and the gate reads only the
// folder that join of node:path makes of the one that it is given (R11).
import assert from "node:assert/strict";
import { mkdirSync, symlinkSync, writeFileSync } from "node:fs";
import { basename, dirname, join } from "node:path";
import { test } from "node:test";
import { call, failure, run, scratchFolders } from "./gates-helpers.mjs";

const { folderWith } = scratchFolders();

const core = "export const core = 1;\n";
const shortest = "the path is not in its shortest form";
const fails = (folder, lines) =>
  assert.deepEqual(call("layers", [folder]), failure("layers", lines));
/** A folder whose data/option.ts has the lines, and where that file fails. */
const importFails = lines => {
  const folder = folderWith({
    "data/option-core.ts": core,
    "data/option.ts": [...lines, ""].join("\n"),
  });
  return { folder, at: join(folder, "data", "option.ts") };
};

test("layers: a path that is not the shortest one fails", () => {
  const folder = folderWith({ "data/option-core.ts": core });
  const at = join(folder, "data", "option.ts");
  const lines = [
    `import "../../${basename(folder)}/data/option-core.ts";`,
    'import "./none/../option-core.ts";',
    'import "../data/option-core.ts";',
    'import ".//option-core.ts";',
    'import "./none/../option-none.ts";',
    'import "./option-core.ts";',
  ];
  writeFileSync(at, [...lines, ""].join("\n"));
  fails(
    folder,
    [1, 2, 3, 4, 5].map(line => `${at}:${line}: ${shortest}`),
  );
});

test("layers: an absolute reference path fails", () => {
  const folder = folderWith({ "data/option-core.ts": core });
  const inside = join(folder, "data", "option-core.ts");
  const outside = `${folder}-outside.ts`;
  writeFileSync(outside, core);
  const at = join(folder, "data", "option.ts");
  const lines = [
    `/// <reference path="${inside}" />`,
    `/// <reference path="${outside}" />`,
    '/// <reference path="option-core.ts" />',
    '/// <reference path="./option-core.ts" />',
    "",
  ];
  writeFileSync(at, lines.join("\n"));
  fails(folder, [
    `${at}:1: ${shortest}`,
    `${at}:2: the path leads out of the folder`,
  ]);
});

test("layers: a path through a link beside the folder fails", () => {
  const folder = folderWith({ "data/option-core.ts": core });
  const name = basename(folder);
  const other = `${folder}-other`;
  mkdirSync(join(other, "child"), { recursive: true });
  mkdirSync(join(other, name, "data"), { recursive: true });
  writeFileSync(join(other, name, "data", "option-core.ts"), core);
  symlinkSync(join(other, "child"), `${folder}-bridge`);
  const path = `../../${name}-bridge/../${name}/data/option-core.ts`;
  const at = join(folder, "data", "option.ts");
  writeFileSync(at, `import "${path}";\n`);
  fails(folder, [`${at}:1: ${shortest}`]);
});

test("layers: counts require behind parentheses and assertions", () => {
  const { folder, at } = importFails([
    '(require)("node:fs");',
    'require!("node:fs");',
    '(require as any)("node:fs");',
    '(require satisfies unknown)("node:fs");',
    '(<any>require)("node:fs");',
    '((require)!)("node:fs");',
  ]);
  fails(
    folder,
    [1, 2, 3, 4, 5, 6].map(line => `${at}:${line}: imports a package`),
  );
});

test("layers: a path below a file is not a folder", () => {
  const folder = folderWith({ "data/option-core.ts": core });
  const below = join(folder, "data", "option-core.ts", "child");
  const expected = failure("layers", [`${below}: not a folder`]);
  assert.deepEqual(call("layers", [below]), expected);
  assert.deepEqual(run("layers", [below]), expected);
});

test("layers: reads the folder that join makes of the one given", () => {
  const { folder, at } = importFails(['import "node:fs";']);
  const given = `${dirname(folder)}/missing/../${basename(folder)}`;
  const expected = failure("layers", [`${at}:1: imports a package`]);
  assert.deepEqual(call("layers", [given]), expected);
  assert.deepEqual(run("layers", [given]), expected);
});
