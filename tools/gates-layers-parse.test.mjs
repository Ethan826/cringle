// The layers gate gives TypeScript only the text of each file that the scan
// accepted (ruling R20). So a folder with a backslash in its name is read
// like any other (R21), and TypeScript opens nothing through a link that the
// scan refused (finding F10).
import assert from "node:assert/strict";
import { symlinkSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import ts from "typescript";
import {
  call,
  failure,
  run,
  scratchFolders,
  success,
} from "./gates-helpers.mjs";

const { folderWith } = scratchFolders();

const core = "export const core = 1;\n";
/** Both ways to run the gate give the output. */
const gives = (folder, expected) => {
  assert.deepEqual(call("layers", [folder]), expected);
  assert.deepEqual(run("layers", [folder]), expected);
};

const names = ["readFile", "fileExists", "directoryExists"];
/**
 * Runs the action with a record of each path that ts.sys is asked for, and
 * puts the old functions back, also if the action throws.
 */
const traced = action => {
  const old = names.map(name => ts.sys[name]);
  const asked = [];
  names.forEach((name, i) => {
    ts.sys[name] = (path, ...rest) => {
      asked.push(path);
      return old[i](path, ...rest);
    };
  });
  try {
    return { value: action(), asked };
  } finally {
    names.forEach((name, i) => {
      ts.sys[name] = old[i];
    });
  }
};

test("layers: a folder with a backslash in its name is read as usual", () => {
  const outer = folderWith({
    "lib\\x/data/option.ts": core,
    "bad\\x/data/option.ts": core,
    "bad\\x/program/step.ts": core,
    "bad\\x/data/option-map.ts": 'import "../program/step.ts";\n',
  });
  gives(join(outer, "lib\\x"), success("layers", "1 files checked"));
  const bad = join(outer, "bad\\x");
  const at = join(bad, "data", "option-map.ts");
  gives(
    bad,
    failure("layers", [`${at}:1: the layer data may not import program`]),
  );
});

test("layers: TypeScript opens nothing through a refused link", () => {
  const outside = folderWith({
    "example/package.json": '{ "name": "example" }\n',
    "example/step.ts": core,
  });
  const folder = folderWith({
    "data/option.ts": 'import "./node_modules/example/step.ts";\n',
  });
  const link = join(folder, "data", "node_modules");
  symlinkSync(outside, link);
  const expected = failure("layers", [`${link}: a symbolic link`]);
  const { value, asked } = traced(() => call("layers", [folder]));
  assert.deepEqual(value, expected);
  assert.deepEqual(run("layers", [folder]), expected);
  assert.deepEqual(
    asked.filter(path => path.startsWith(folder)),
    [],
  );
});

test("layers: the trace of ts.sys records each path and is undone", () => {
  const folder = folderWith({ "data/option.ts": core });
  const path = join(folder, "data", "option.ts");
  const before = names.map(name => ts.sys[name]);
  const { value, asked } = traced(() => [
    ts.sys.readFile(path),
    ts.sys.fileExists(path),
    ts.sys.directoryExists(folder),
  ]);
  assert.deepEqual(value, [core, true, true]);
  assert.deepEqual(asked, [path, path, folder]);
  assert.deepEqual(
    names.map(name => ts.sys[name]),
    before,
  );
  assert.throws(() =>
    traced(() => {
      throw new Error("planted");
    }),
  );
  assert.deepEqual(
    names.map(name => ts.sys[name]),
    before,
  );
});
