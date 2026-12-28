// Line width. The formatter does not wrap a comment or a string, so a line
// can pass `bun run format:check` and still be too wide.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./gates-helpers.mjs";

const widthLimit = 80;
const widthFolders = ["src", "test", "tools"];
const isCode = name => name.endsWith(".ts") || name.endsWith(".mjs");

test(`every line of the code fits in ${widthLimit} columns`, () => {
  const files = widthFolders.flatMap(folder =>
    readdirSync(join(root, folder), { recursive: true })
      .filter(isCode)
      .map(name => join(folder, name)),
  );
  assert.notDeepEqual(files, []);
  const wide = files.flatMap(file =>
    readFileSync(join(root, file), "utf8")
      .split("\n")
      .flatMap((line, index) =>
        line.length > widthLimit ? [`${file}:${index + 1}`] : [],
      ),
  );
  assert.deepEqual(wide, []);
});
