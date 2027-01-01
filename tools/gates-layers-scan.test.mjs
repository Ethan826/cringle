// The layers gate on what the scan of the folder finds: the folder given with
// a slash at its end (ruling R14), an import of an entry that the scan
// refused or of a path below one (R15), and a name with a sign that is not
// allowed (R16).
import assert from "node:assert/strict";
import { symlinkSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import {
  call,
  failure,
  run,
  scratchFolders,
  success,
} from "./gates-helpers.mjs";

const { folderWith } = scratchFolders();

const core = "export const core = 1;\n";
const good = () => folderWith({ "data/option-core.ts": core });
/** Both ways to run the gate give the output. */
const gives = (folder, expected) => {
  assert.deepEqual(call("layers", [folder]), expected);
  assert.deepEqual(run("layers", [folder]), expected);
};

test("layers: an import through a link to itself gives no further line", () => {
  const folder = folderWith({
    "data/option.ts": 'import "./loop/step.ts";\n',
    "data/option-map.ts": 'import "node:fs";\n',
  });
  const loop = join(folder, "data", "loop");
  symlinkSync(loop, loop);
  gives(
    folder,
    failure("layers", [
      `${loop}: a symbolic link`,
      `${join(folder, "data", "option-map.ts")}:1: imports a package`,
    ]),
  );
});

test("layers: an import below a refused entry gives no further line", () => {
  const folder = folderWith({
    "data/option.ts": [
      'import "./inner/none.ts";',
      'import "../lib/none.ts";',
      'import "../program/none.ts";',
      'import "./none/none.ts";',
      "",
    ].join("\n"),
    "data/inner/step.ts": core,
    "lib/step.ts": core,
    program: "Not a folder.\n",
  });
  const only = "only generic, data, program, run and tsconfig.json go here";
  gives(
    folder,
    failure("layers", [
      `${join(folder, "data", "inner")}: a folder inside a layer`,
      `${join(folder, "data", "option.ts")}:4: no file has exactly this path`,
      `${join(folder, "lib")}: ${only}`,
      `${join(folder, "program")}: ${only}`,
    ]),
  );
});

test("layers: a name with a sign that is not allowed fails", () => {
  const folder = folderWith({
    "generic/a\\b.ts": 'import "node:fs";\n',
    "generic/a b.ts": core,
    "generic/a,b.ts": core,
    "generic/a\nb.ts": core,
    "generic/Ok_name-1.x.ts": core,
    "data/option.ts": 'import "../generic/a\\\\b.ts";\n',
  });
  const sign = "the name has a sign that is not allowed";
  gives(
    folder,
    failure("layers", [
      `${join(folder, "generic", "a\nb.ts")}: ${sign}`,
      `${join(folder, "generic", "a b.ts")}: ${sign}`,
      `${join(folder, "generic", "a,b.ts")}: ${sign}`,
      `${join(folder, "generic", "a\\b.ts")}: ${sign}`,
    ]),
  );
});

test("layers: a link given with a slash at its end fails", () => {
  const link = `${good()}-link`;
  symlinkSync(good(), link);
  gives(`${link}/`, failure("layers", [`${link}: a symbolic link`]));
});

test("layers: a folder given with a slash at its end prints without it", () => {
  gives(`${good()}/`, success("layers", "1 files checked"));
  const empty = folderWith({});
  gives(`${empty}/`, failure("layers", [`${empty}: no .ts file in a layer`]));
  const folder = folderWith({ "data/option.ts": 'import "node:fs";\n' });
  const at = join(folder, "data", "option.ts");
  gives(`${folder}/`, failure("layers", [`${at}:1: imports a package`]));
});
