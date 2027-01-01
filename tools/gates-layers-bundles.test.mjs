// Each public module loads only the files that it needs (decision 64), and
// the compiler reads every file of src. Bun lists the files that it read for
// a bundle as the keys of metafile.inputs, also a file that adds no code to
// the bundle. `tsc --listFilesOnly` prints every file that tsc reads.
// Bun.build exists only on Bun, and `bun run gates` runs this file on Bun.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readdirSync } from "node:fs";
import { join, relative } from "node:path";
import { test } from "node:test";
import { root } from "./gates-helpers.mjs";

/** The files that Bun must read for each public module, and no others. */
const bundles = {
  "src/data/option.ts": [
    "src/generic/arguments.ts",
    "src/data/option-core.ts",
    "src/data/option-map.ts",
    "src/data/option.ts",
  ],
  "src/data/result.ts": [
    "src/generic/arguments.ts",
    "src/data/option-core.ts",
    "src/data/result-core.ts",
    "src/data/result-error.ts",
    "src/data/result-map.ts",
    "src/data/result.ts",
  ],
  "src/generic/pipe.ts": ["src/generic/pipe.ts"],
};

for (const [module, files] of Object.entries(bundles))
  test(`layers: a bundle of ${module} alone reads only its files`, async () => {
    const result = await Bun.build({
      entrypoints: [join(root, module)],
      metafile: true,
    });
    assert.equal(result.success, true);
    const read = Object.keys(result.metafile.inputs).sort();
    assert.deepEqual(read, [...files].sort());
  });

test("layers: tsc -p src reads every .ts file below src", () => {
  const tsc = join(root, "node_modules", "typescript", "bin", "tsc");
  const listed = spawnSync(
    process.execPath,
    [tsc, "-p", "src", "--listFilesOnly"],
    { cwd: root, encoding: "utf8" },
  );
  assert.equal(listed.status, 0);
  const src = join(root, "src");
  const read = listed.stdout
    .split("\n")
    .filter(path => path.startsWith(`${src}/`))
    .map(path => relative(root, path))
    .sort();
  const onDisk = readdirSync(src, { recursive: true })
    .filter(name => name.endsWith(".ts"))
    .map(name => join("src", name))
    .sort();
  assert.ok(onDisk.length > 0);
  assert.deepEqual(read, onDisk);
});
