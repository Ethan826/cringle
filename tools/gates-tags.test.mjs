// Runs the tag gate on small folders written for each case, and compares the
// exit code and the message. It must reject what it claims to reject and
// accept a clean folder, or a green check means nothing.
// gates-tag-cases.test.mjs holds the further cases.
import assert from "node:assert/strict";
import { readdirSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import {
  call,
  failure,
  importLine,
  owner,
  ownLines,
  root,
  run,
  scratchFolders,
  success,
} from "./gates-helpers.mjs";

const { folderWith, goodTags } = scratchFolders();

/** A line for each way to touch the tag of `Tagged`, which `owner` owns. */
const foreignUses = {
  property: "export const read = (x: Tagged) => x._tag;",
  element: 'export const read = (x: Tagged) => x["_tag"];',
  destructured: "export const read = ({ _tag }: Tagged) => _tag;",
  renamed: "export const read = ({ _tag: tag }: Tagged) => tag;",
  in: 'export const read = (x: Tagged) => "_tag" in x;',
  written: 'export const made: Tagged = { _tag: "A", value: 1 };',
};

/** A folder whose user file has `use` on line 2 after its own lines. */
const badTags = (use, own = []) =>
  folderWith({
    "owner.ts": owner,
    "user.ts": [importLine, use, ...own, ""].join("\n"),
  });
const leakAt = (folder, line) =>
  `${join(folder, "user.ts")}:${line}: use a constructor or predicate`;

test("tags: a clean folder passes", () => {
  assert.deepEqual(
    run("tags", [goodTags()]),
    success("tags", "2 files checked"),
  );
});

for (const [form, use] of Object.entries(foreignUses)) {
  test(`tags: rejects another file's tag, ${form}`, () => {
    const folder = badTags(use);
    assert.deepEqual(
      call("tags", [folder]),
      failure("tags", [leakAt(folder, 2)]),
    );
  });
  test(`tags: rejects it in a file with its own tag, ${form}`, () => {
    const folder = badTags(use, ownLines);
    assert.deepEqual(
      call("tags", [folder]),
      failure("tags", [leakAt(folder, 2)]),
    );
  });
}

test("tags: a file may use its own tag", () => {
  const user = [importLine, ...ownLines, ""].join("\n");
  const folder = folderWith({ "owner.ts": owner, "user.ts": user });
  assert.deepEqual(call("tags", [folder]), success("tags", "2 files checked"));
});

test("tags: names a bad file in the first folder and in the second", () => {
  const good = goodTags();
  const bad = badTags(foreignUses.property);
  const expected = failure("tags", [leakAt(bad, 2)]);
  assert.deepEqual(call("tags", [bad, good]), expected);
  assert.deepEqual(call("tags", [good, bad]), expected);
});

test("tags: rejects another file's tag in a .types.ts file", () => {
  const folder = folderWith({
    "owner.ts": owner,
    "reader.types.ts": [importLine, foreignUses.property, ""].join("\n"),
  });
  const at = `${join(folder, "reader.types.ts")}:2`;
  assert.deepEqual(
    call("tags", [folder]),
    failure("tags", [`${at}: use a constructor or predicate`]),
  );
});

/** The folders that the check gives to the tag gate. */
const taggedFolders = ["src", "sketch/tracked"];
/** Every TypeScript file in a folder of the repository and below it. */
const sourcesIn = folder =>
  readdirSync(join(root, folder), { recursive: true, withFileTypes: true })
    .filter(entry => entry.isFile() && entry.name.endsWith(".ts"))
    .map(entry => entry.name);

test("tags: the run on src and the sketch counts every .types.ts file", () => {
  const counts = taggedFolders.map(folder => ({
    all: sourcesIn(folder).length,
    types: sourcesIn(folder).filter(name => name.endsWith(".types.ts")).length,
  }));
  // The count must include files that end in .types.ts, so the sketch needs
  // some, or the check below would say nothing about them.
  assert.ok(counts.every(({ all }) => all > 0));
  assert.ok(counts.some(({ types }) => types > 0));
  const total = counts.reduce((sum, { all }) => sum + all, 0);
  assert.deepEqual(
    run("tags", taggedFolders),
    success("tags", `${total} files checked`),
  );
});
