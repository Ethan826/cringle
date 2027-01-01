// Runs every test of the gates. Bun exits 0 when a named test file is missing,
// as long as another one is there, so this file imports them all. An import
// that finds nothing fails. It cannot see that a file has lost some tests.
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./gates-helpers.mjs";
import "./gates-folders.test.mjs";
import "./gates-lean-names.test.mjs";
import "./gates-lean-parts.test.mjs";
import "./gates-layers-bundles.test.mjs";
import "./gates-layers-input.test.mjs";
import "./gates-layers-output.test.mjs";
import "./gates-layers-parse.test.mjs";
import "./gates-layers-paths.test.mjs";
import "./gates-layers-scan.test.mjs";
import "./gates-layers.test.mjs";
import "./gates-lines.test.mjs";
import "./gates-search-parts.test.mjs";
import "./gates-status.test.mjs";
import "./gates-tag-cases.test.mjs";
import "./gates-tags.test.mjs";
import "./gates-timings.test.mjs";
import "./gates-tsdoc.test.mjs";
import "./gates-width.test.mjs";

const read = path => readFileSync(join(root, path), "utf8");

test("gates: this file imports every test file of a gate", () => {
  const onDisk = readdirSync(join(root, "tools"))
    .filter(name => /^gates-.*\.test\.mjs$/.test(name))
    .sort();
  const imported = read("tools/gates.test.mjs")
    .split("\n")
    .flatMap(line => /^import "\.\/(.+)";$/.exec(line)?.slice(1) ?? [])
    .sort();
  assert.ok(onDisk.length > 0);
  assert.deepEqual(imported, onDisk);
});

const commands = [
  "bun test ./tools/gates.test.mjs",
  "bun tools/tags.mjs src sketch/tracked",
  "bun tools/tsdoc.mjs src",
  "bun tools/layers.mjs src",
  "bun tools/lines.mjs src test tools",
];
for (const command of commands)
  test(`gates: bun run gates runs ${command}`, () => {
    const { gates } = JSON.parse(read("package.json")).scripts;
    assert.ok(gates.split(" && ").includes(command));
  });
