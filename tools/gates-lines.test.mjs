// Runs the line gate on small folders written for each case, and compares the
// exit code and the message. A file of 251 lines must fail and one of 250
// must pass, with or without a newline at the end.
import assert from "node:assert/strict";
import { mkdirSync, readdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import {
  call,
  failure,
  root,
  run,
  scratchFolders,
  success,
} from "./gates-helpers.mjs";

const { folderWith, emptyFolder, missingFolder, folderOfFolder } =
  scratchFolders();

const limit = 250;
const endings = { "with a last newline": "\n", "without one": "" };
/** A text of `count` lines, with `end` after the last. */
const linesOf = (count, end) => Array(count).fill("//").join("\n") + end;
const tooLong = file => `${file}: ${limit + 1} lines, the limit is ${limit}`;
const goodFolder = () => folderWith({ "good.ts": linesOf(1, "\n") });

for (const [ending, end] of Object.entries(endings)) {
  test(`lines: passes ${limit} lines, ${ending}`, () => {
    const folder = folderWith({ "full.ts": linesOf(limit, end) });
    assert.deepEqual(
      call("lines", [folder]),
      success("lines", "1 files checked"),
    );
  });
  test(`lines: rejects ${limit + 1} lines, ${ending}`, () => {
    const folder = folderWith({ "long.ts": linesOf(limit + 1, end) });
    assert.deepEqual(
      run("lines", [folder]),
      failure("lines", [tooLong(join(folder, "long.ts"))]),
    );
  });
}

test("lines: reads .ts and .mjs below a folder, and no other ending", () => {
  const long = linesOf(limit + 1, "\n");
  const folder = folderWith({ "page.md": long, "notes.mjs.txt": long });
  const inner = join(folder, "inner");
  mkdirSync(inner);
  const read = ["a.ts", "b.mjs"].map(name => join(inner, name));
  for (const file of read) writeFileSync(file, long);
  const result = call("lines", [folder]);
  assert.deepEqual(
    { ...result, stderr: result.stderr.split("\n").sort() },
    {
      ...failure("lines", []),
      stderr: failure("lines", read.map(tooLong)).stderr.split("\n").sort(),
    },
  );
});

test("lines: counts blank lines", () => {
  const folder = folderWith({ "blank.ts": "\n".repeat(limit + 1) });
  assert.deepEqual(
    call("lines", [folder]),
    failure("lines", [tooLong(join(folder, "blank.ts"))]),
  );
});

test("lines: counts an empty file as checked", () => {
  const folder = folderWith({ "empty.ts": "" });
  assert.deepEqual(
    call("lines", [folder]),
    success("lines", "1 files checked"),
  );
});

test("lines: fails when no folder is named", () => {
  assert.deepEqual(
    run("lines", []),
    failure("lines", ["name at least one folder"]),
  );
});

const unreadable = {
  "an empty folder": [emptyFolder, "has no files to check"],
  "a folder whose only .ts is a folder": [
    folderOfFolder,
    "has no files to check",
  ],
  "a missing folder": [missingFolder, "is not a folder"],
};
for (const [kind, [make, reason]] of Object.entries(unreadable))
  test(`lines: fails for ${kind}, alone or beside a good one`, () => {
    const folder = make();
    const expected = failure("lines", [`${folder} ${reason}`]);
    assert.deepEqual(call("lines", [folder]), expected);
    assert.deepEqual(call("lines", [goodFolder(), folder]), expected);
  });

/** The folders that the check gives to the line gate. */
const checkedFolders = ["src", "test", "tools"];
/** The files of one ending in a folder of the repository and below it. */
const filesEnding = (folder, ending) =>
  readdirSync(join(root, folder), {
    recursive: true,
    withFileTypes: true,
  }).filter(entry => entry.isFile() && entry.name.endsWith(ending)).length;

test("lines: the run on the code counts every .ts and .mjs file", () => {
  // Each ending must be present where the count is to say something of it.
  assert.ok(filesEnding("src", ".ts") > 0);
  assert.ok(filesEnding("test", ".mjs") > 0);
  assert.ok(filesEnding("tools", ".mjs") > 0);
  const total = checkedFolders
    .flatMap(folder => [".ts", ".mjs"].map(end => filesEnding(folder, end)))
    .reduce((sum, count) => sum + count, 0);
  assert.deepEqual(
    run("lines", checkedFolders),
    success("lines", `${total} files checked`),
  );
});
