// What the tag gate and the TSDoc gate do alike with the folders that they
// are given. The command is started where the case is about its arguments.
import assert from "node:assert/strict";
import { test } from "node:test";
import { call, failure, run, scratchFolders } from "./gates-helpers.mjs";

const { emptyFolder, missingFolder, folderOfFolder, goodTags, goodDocs } =
  scratchFolders();

const goodFolders = { tags: goodTags, tsdoc: goodDocs };
for (const [gate, good] of Object.entries(goodFolders)) {
  test(`${gate}: fails when no folder is named`, () => {
    assert.deepEqual(
      run(gate, []),
      failure(gate, ["name at least one folder"]),
    );
  });
  test(`${gate}: fails for an empty folder beside a good one`, () => {
    const empty = emptyFolder();
    const expected = failure(gate, [`${empty} has no files to check`]);
    assert.deepEqual(call(gate, [empty]), expected);
    assert.deepEqual(call(gate, [good(), empty]), expected);
  });
  test(`${gate}: fails for a folder whose only .ts is a folder`, () => {
    const folder = folderOfFolder();
    const expected = failure(gate, [`${folder} has no files to check`]);
    assert.deepEqual(call(gate, [folder]), expected);
    assert.deepEqual(call(gate, [good(), folder]), expected);
  });
  test(`${gate}: fails for a missing folder beside a good one`, () => {
    const missing = missingFolder();
    const expected = failure(gate, [`${missing} is not a folder`]);
    assert.deepEqual(call(gate, [missing]), expected);
    assert.deepEqual(run(gate, [good(), missing]), expected);
  });
}
