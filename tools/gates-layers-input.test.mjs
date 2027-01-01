// The layers gate on folders that it must refuse for their files or for the
// paths of their imports: the input domain and the rule about folders.
import assert from "node:assert/strict";
import { mkdirSync, symlinkSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { call, failure, run, scratchFolders } from "./gates-helpers.mjs";

const { folderWith, missingFolder } = scratchFolders();

const core = "export const core = 1;\n";
/** A folder that passes, with the files added to it. */
const withGood = (files = {}) =>
  folderWith({ "data/option-core.ts": core, ...files });
const fails = (folder, lines) =>
  assert.deepEqual(call("layers", [folder]), failure("layers", lines));

test("layers: needs exactly one folder", () => {
  const expected = failure("layers", ["name exactly one folder"]);
  assert.deepEqual(run("layers", []), expected);
  assert.deepEqual(call("layers", [withGood(), withGood()]), expected);
});

test("layers: fails for a folder that does not exist, or a file", () => {
  const missing = missingFolder();
  fails(missing, [`${missing}: not a folder`]);
  const file = join(withGood(), "data", "option-core.ts");
  fails(file, [`${file}: not a folder`]);
});

test("layers: fails for a folder that is a symbolic link", () => {
  const link = `${withGood()}-link`;
  symlinkSync(withGood(), link);
  fails(link, [`${link}: a symbolic link`]);
});

test("layers: fails when no layer has a .ts file", () => {
  const empty = folderWith({});
  fails(empty, [`${empty}: no .ts file in a layer`]);
  const layers = folderWith({ "tsconfig.json": "{}\n" });
  for (const layer of ["generic", "data", "program", "run"])
    mkdirSync(join(layers, layer));
  fails(layers, [`${layers}: no .ts file in a layer`]);
});

test("layers: fails for an entry in a layer that is not a .ts file", () => {
  const folder = withGood({
    "data/notes.md": "Notes.\n",
    "program/inner/step.ts": 'import "node:fs";\n',
  });
  fails(folder, [
    `${join(folder, "data", "notes.md")}: not a .ts file`,
    `${join(folder, "program", "inner")}: a folder inside a layer`,
  ]);
});

test("layers: fails for a symbolic link in a layer and beside them", () => {
  const folder = withGood();
  const target = join(folder, "data", "option-core.ts");
  symlinkSync(target, join(folder, "data", "option-link.ts"));
  symlinkSync(join(folder, "data"), join(folder, "run"));
  fails(folder, [
    `${join(folder, "data", "option-link.ts")}: a symbolic link`,
    `${join(folder, "run")}: a symbolic link`,
  ]);
});

const only = "only generic, data, program, run and tsconfig.json go here";
test("layers: fails for any other file or folder beside the layers", () => {
  const folder = withGood({
    "index.ts": 'import "node:fs";\n',
    "lib/step.ts": 'import "node:fs";\n',
    "tsconfig.json/inner.json": "{}\n",
  });
  writeFileSync(join(folder, "program"), "Not a folder.\n");
  fails(folder, [
    `${join(folder, "index.ts")}: ${only}`,
    `${join(folder, "lib")}: ${only}`,
    `${join(folder, "program")}: ${only}`,
    `${join(folder, "tsconfig.json")}: ${only}`,
  ]);
});

test("layers: an import of a misplaced file gives no further line", () => {
  const folder = withGood({
    "data/option.ts": [
      'import "../index.ts";',
      'import "./inner/step.ts";',
      'import "./option-link.ts";',
      "",
    ].join("\n"),
    "data/inner/step.ts": core,
    "index.ts": core,
  });
  symlinkSync(
    join(folder, "data", "option-core.ts"),
    join(folder, "data", "option-link.ts"),
  );
  fails(folder, [
    `${join(folder, "data", "inner")}: a folder inside a layer`,
    `${join(folder, "data", "option-link.ts")}: a symbolic link`,
    `${join(folder, "index.ts")}: ${only}`,
  ]);
});

/** A folder whose data/option.ts has the lines, and where that file fails. */
const importFails = (lines, files = {}) => {
  const folder = withGood({
    "data/option.ts": [...lines, ""].join("\n"),
    ...files,
  });
  return { folder, at: join(folder, "data", "option.ts") };
};

test("layers: fails for a path that is not a plain string", () => {
  const { folder, at } = importFails([
    "const name = `./option-core.ts`;",
    'import("./option" + "-core.ts");',
    "require(name);",
    "import(`./${name}`);",
    "export type T = import(`./${name}`);",
    "require();",
  ]);
  const lines = [2, 3, 4, 5, 6];
  fails(
    folder,
    lines.map(line => `${at}:${line}: the path is not a plain string`),
  );
});

test("layers: fails for a path without .ts at its end", () => {
  const { folder, at } = importFails([
    'import "./option-core";',
    'import "./option-core.js";',
  ]);
  fails(folder, [
    `${at}:1: the path does not end in .ts`,
    `${at}:2: the path does not end in .ts`,
  ]);
});

test("layers: fails for a file that does not exist", () => {
  const { folder, at } = importFails(['import "./option-none.ts";']);
  fails(folder, [`${at}:1: no file has exactly this path`]);
});

test("layers: fails for a wrong capital letter", () => {
  const { folder, at } = importFails(['import "./Option-core.ts";']);
  fails(folder, [`${at}:1: no file has exactly this path`]);
});

test("layers: fails for a package and a module of Node", () => {
  const { folder, at } = importFails([
    'import "option-core.ts";',
    'import "node:fs";',
    'import "typescript";',
  ]);
  fails(folder, [
    `${at}:1: imports a package`,
    `${at}:2: imports a package`,
    `${at}:3: imports a package`,
  ]);
});

test("layers: fails for a path that leads out of the folder", () => {
  const { folder, at } = importFails(['import "../../outside.ts";']);
  writeFileSync(join(dirname(folder), "outside.ts"), core);
  fails(folder, [`${at}:1: the path leads out of the folder`]);
});

test("layers: a file that cannot be parsed fails, and only for that", () => {
  const folder = withGood({
    "data/option.ts": 'import "node:fs";\nexport const = ;\n',
    "data/option-map.ts": 'import "node:fs";\n',
  });
  fails(folder, [
    `${join(folder, "data", "option-map.ts")}:1: imports a package`,
    `${join(folder, "data", "option.ts")}: TypeScript cannot parse`,
  ]);
});
