// Every .ts and .mjs file in the named folders and below has at most 250
// lines. A last line without a newline counts.
// Usage: bun tools/lines.mjs FOLDER...
//
// It counts newline characters, so it cannot see a line that ends in a
// carriage return alone; the formatter rewrites those. It does not read a
// file with another ending, such as .js or .mts, or a symbolic link to a
// file, and it says nothing about a folder that the command does not name.
// tools/gates-lines.test.mjs holds the cases.
import { readFileSync } from "node:fs";
import { filesInEach, resultOf, runAsCommand } from "./gate.mjs";

const limit = 250;
const isChecked = name => name.endsWith(".ts") || name.endsWith(".mjs");

/** The newlines, and one more for a last line that has none. */
const lineCount = text => {
  const pieces = text.split("\n");
  return pieces.at(-1) === "" ? pieces.length - 1 : pieces.length;
};
const tooLong = file => {
  const count = lineCount(readFileSync(file, "utf8"));
  return count > limit
    ? [`${file}: ${count} lines, the limit is ${limit}`]
    : [];
};

/** The exit code and output of the gate on the folders. */
export const checkLines = folders => {
  const { files, failures } = filesInEach(folders, isChecked);
  return resultOf(
    "lines",
    [...failures, ...files.flatMap(tooLong)],
    `${files.length} files checked`,
  );
};

if (import.meta.main) runAsCommand(checkLines);
