// The slow search in parts that run side by side, and the check that all of
// them together did the whole search. .github/workflows/search.yml uses it.
// Usage: bun tools/search-parts.mjs run PART
//        bun tools/search-parts.mjs join FOLDER
//
// `run` does one part. `join` reads FOLDER/PART.txt, the output of each part.
// It compares counts, not names, so it cannot see a program that was replaced
// by another. The number of runs is not pinned. A share such as 1/4 is taken
// from the line that the search prints about itself.
// tools/gates-search-parts.test.mjs holds the cases.
import { spawnSync } from "node:child_process";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { resultOf } from "./gate.mjs";

const search = "sketch/tracked/search/search.mjs";
/** How many disagreements a failing search prints in full. */
const shown = "5";
const part = (id, runtime, ...args) => ({ id, runtime, args });

/** Every part, with the runtime and the arguments of its search. */
export const parts = [
  part("wide", "bun", "wide", "5", shown),
  part("deep", "bun", "deep", "6", shown),
  part("closing-0", "bun", "closing", "6", shown, "0/4"),
  part("closing-1", "bun", "closing", "6", shown, "1/4"),
  part("closing-2", "bun", "closing", "6", shown, "2/4"),
  part("closing-3", "bun", "closing", "6", shown, "3/4"),
  part("tags", "bun", "tags", "6", shown),
  part("operations", "bun", "operations", "6", shown),
  part("random-tags", "bun", "randomtags", "90000", shown),
  part("random-bun", "bun", "random", "90000", shown),
  part("random-node", "node", "random", "20000", shown),
];

/** The programs of each exhaustive search. A change of a grammar moves them. */
export const programCounts = {
  wide: 395_510,
  deep: 33_390,
  closing: 788_200,
  tags: 100_464,
  operations: 261_198,
};

/** The search, limit and share that a report names, and its programs. */
const reportLine = new RegExp(
  "^(\\w+): (\\d+) programs(?:, seed \\d+| up to size (\\d+))"
    + "(?:, part (\\S+))?, [1-9]\\d* runs$",
);
const lastLine = "0 disagreements or broken invariants";

/** The programs that a part reports, or why its report is refused. */
const readReport = ({ id, args: [name, limit, , share] }, output) => {
  if (output === undefined) return { failures: [`${id}: no output`] };
  const [first, ...rest] = output.trimEnd().split("\n");
  const [, found, programs, size = programs, part] =
    reportLine.exec(first) ?? [];
  const isOwn = found === name && size === limit && part === share;
  if (!isOwn) {
    const wanted = [name, limit, shown, share].filter(Boolean).join(" ");
    return { failures: [`${id}: expected the report of "${wanted}"`] };
  }
  const isClean = rest.at(-1) === lastLine;
  const failures = isClean ? [] : [`${id}: did not report 0 disagreements`];
  return { failures, name, programs: Number(programs) };
};

/** Why a search lost or gained programs. Without every part it says nothing. */
const checkCount =
  reports =>
  ([name, expected]) => {
    const own = reports.filter(report => report.name === name);
    const listed = parts.filter(({ args }) => args[0] === name);
    if (own.length !== listed.length) return [];
    const total = own.reduce((sum, { programs }) => sum + programs, 0);
    return total === expected
      ? []
      : [`${name}: ${total} programs, expected ${expected}`];
  };

/** Every reason to refuse the outputs, which are keyed by part. */
export const checkOutputs = outputs => {
  const listed = new Set(parts.map(({ id }) => id));
  const reports = parts.map(each => readReport(each, outputs[each.id]));
  return [
    ...Object.keys(outputs)
      .filter(id => !listed.has(id))
      .map(id => `${id}: not a listed part`),
    ...reports.flatMap(({ failures }) => failures),
    ...Object.entries(programCounts).flatMap(checkCount(reports)),
  ];
};

const runPart = id => {
  const found = parts.find(each => each.id === id);
  if (!found) throw Error(`${id} is not a listed part`);
  const { runtime, args } = found;
  const { status, error } = spawnSync(runtime, [search, ...args], {
    stdio: "inherit",
  });
  if (error) throw error;
  return status ?? 1;
};
const joinParts = folder => {
  const outputs = Object.fromEntries(
    readdirSync(folder).map(file => [
      file.replace(/\.txt$/, ""),
      readFileSync(join(folder, file), "utf8"),
    ]),
  );
  const { status, stdout, stderr } = resultOf(
    "search parts",
    checkOutputs(outputs),
    `${parts.length} parts did the whole search`,
  );
  process.stdout.write(stdout);
  process.stderr.write(stderr);
  return status;
};

if (import.meta.main) {
  const [command, target] = process.argv.slice(2);
  const commands = { run: runPart, join: joinParts };
  if (!Object.hasOwn(commands, command) || !target)
    throw Error("usage: bun tools/search-parts.mjs run PART | join FOLDER");
  process.exitCode = commands[command](target);
}
