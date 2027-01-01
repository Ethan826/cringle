// The whole output of the layers gate: the order of its failures, a folder
// that passes, and the run on the real src.
import assert from "node:assert/strict";
import { readdirSync } from "node:fs";
import { basename, dirname, join } from "node:path";
import { test } from "node:test";
import {
  call,
  failure,
  root,
  run,
  scratchFolders,
  success,
} from "./gates-helpers.mjs";

const { folderWith } = scratchFolders();

test("layers: lists every failure, in order", () => {
  const folder = folderWith({
    "data/option.ts": 'import "../generic/a.ts";\n',
    "generic/a.ts": 'import "../data/option.ts";\n',
    "data/maybe.ts": [
      "// Line 1.",
      'import "./missing.ts";',
      ...Array.from({ length: 7 }, (_, i) => `// Line ${i + 3}.`),
      'import "./option.js"; import "node:fs";',
      "",
    ].join("\n"),
  });
  const [maybe, option, a] = [
    join(folder, "data", "maybe.ts"),
    join(folder, "data", "option.ts"),
    join(folder, "generic", "a.ts"),
  ];
  const given = `${dirname(folder)}/./${basename(folder)}`;
  assert.deepEqual(
    run("layers", [given]),
    failure("layers", [
      `${maybe}: the name starts with none of option, result, exit`,
      `${maybe}:2: no file has exactly this path`,
      `${maybe}:10: imports a package`,
      `${maybe}:10: the path does not end in .ts`,
      `${option}, ${a}: a cycle of imports`,
      `${a}:1: the layer generic may not import data`,
    ]),
  );
});

test("layers: an import over several lines fails at its first line", () => {
  const folder = folderWith({
    "program/step.ts": "export const step = 1;\n",
    "data/option.ts": [
      "// Line 1.",
      "import {",
      "  step,",
      '} from "../program/step.ts";',
      "",
    ].join("\n"),
  });
  const at = join(folder, "data", "option.ts");
  assert.deepEqual(
    call("layers", [folder]),
    failure("layers", [`${at}:2: the layer data may not import program`]),
  );
});

test("layers: a /// <reference types> below line 1 fails at its line", () => {
  const folder = folderWith({
    "data/option.ts": [
      "// Line 1.",
      "// Line 2.",
      '/// <reference types="node" />',
      "",
    ].join("\n"),
  });
  const at = join(folder, "data", "option.ts");
  assert.deepEqual(
    call("layers", [folder]),
    failure("layers", [`${at}:3: imports a package`]),
  );
});

test("layers: a folder that follows every rule passes", () => {
  const folder = folderWith({
    "tsconfig.json": "{}\n",
    "generic/pipe.ts": [
      '// import "node:fs";',
      "export const text = 'import \"node:fs\";';",
      'export const also = "../program/step.ts";',
      "export const id = <A>(a: A): A => a;",
      "",
    ].join("\n"),
    "generic/unused.ts": "/* require('node:fs') */\n",
    "data/option-core.ts": '/// <reference lib="es2024" />\n',
    "data/option.ts": [
      'import "./option-core.ts";',
      'import { id } from "../generic/pipe.ts";',
      "export const some = id(1);",
      "",
    ].join("\n"),
    "data/result.ts": 'import type {} from "./option.ts";\n',
    "program/step.ts": [
      'import { some } from "../data/option.ts";',
      "type Module = { require: (path: string) => unknown };",
      'export const load = (m: Module) => m.require("node:fs");',
      "export const step = some;",
      "",
    ].join("\n"),
    "program/unused.ts": 'export type T = typeof import("./step.ts");\n',
    "run/run.ts": [
      'import { step } from "../program/step.ts";',
      'import "../generic/pipe.ts";',
      "export const run = step;",
      "",
    ].join("\n"),
  });
  assert.deepEqual(
    call("layers", [folder]),
    success("layers", "8 files checked"),
  );
});

test("layers: the run on src passes and reads every file there", () => {
  const count = readdirSync(join(root, "src"), { recursive: true }).filter(
    name => name.endsWith(".ts"),
  ).length;
  assert.ok(count > 0);
  assert.deepEqual(
    run("layers", ["src"]),
    success("layers", `${count} files checked`),
  );
});
