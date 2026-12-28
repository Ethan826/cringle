// Compares two versions of the sketch on this machine and prints two tables.
// Usage: bun tools/timings/compare.mjs RUNTIME BEFORE AFTER [ROUNDS]
//
// This reports, and is no gate: a slower version does not fail. It fails when
// a version cannot be measured or when the two did different work. Run it in
// GitHub Actions and not on a busy machine. BEFORE and AFTER with the same
// code show how much the noise is. docs/backlog.md says what is
// known about the smallest slowdown that it shows.
import { execFile, execFileSync } from "node:child_process";
import { appendFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";
import { blockNames } from "./cases.mjs";
import { chanceOfFalseVerdict, compareRounds, orderOf } from "./verdict.mjs";

const [runtime, beforeRoot, afterRoot, roundsText = "10"] =
  process.argv.slice(2);
if (!afterRoot) throw Error("usage: compare.mjs RUNTIME BEFORE AFTER [ROUNDS]");
const depthSamples = 5;
const roots = { before: beforeRoot, after: afterRoot };
const script = name => join(import.meta.dirname, name);

/** Runs the jobs, as many at once as there are processors. */
const inPool = async jobs => {
  const waiting = [...jobs.entries()];
  const results = [];
  const worker = async () => {
    for (let next = waiting.shift(); next; next = waiting.shift()) {
      const [index, job] = next;
      results[index] = await job();
    }
  };
  await Promise.all(Array.from({ length: availableParallelism() }, worker));
  return results;
};
const depthJob = (root, block) => async () => {
  const run = promisify(execFile);
  const { stdout } = await run(runtime, [script("depth.mjs"), root, block]);
  return Number(stdout);
};
/** One process can find another depth than the next, so each block has five. */
const measureDepths = async () => {
  const cells = blockNames.flatMap(block =>
    [beforeRoot, afterRoot].map(root => ({ root, block })),
  );
  const jobs = cells.flatMap(({ root, block }) =>
    Array.from({ length: depthSamples }, () => depthJob(root, block)),
  );
  const depths = await inPool(jobs);
  const spreads = cells.map((_, index) => {
    const own = depths.slice(index * depthSamples, (index + 1) * depthSamples);
    return `${Math.min(...own)} to ${Math.max(...own)}`;
  });
  return blockNames.map((block, i) => [
    block,
    ...spreads.slice(2 * i, 2 * i + 2),
  ]);
};
const timesIn = root =>
  JSON.parse(
    execFileSync(runtime, [script("measure.mjs"), root], { encoding: "utf8" }),
  );
/** One round more than asked for, because the first is thrown away. */
const measureRounds = () =>
  Array.from({ length: Number(roundsText) + 1 }, (_, round) =>
    Object.fromEntries(
      orderOf(round).map(side => [side, timesIn(roots[side])]),
    ),
  ).slice(1);

const table = (headings, rows) =>
  [headings, headings.map(() => "---"), ...rows]
    .map(cells => `| ${cells.join(" | ")} |`)
    .join("\n");
const timeRow = ({ name, before, after, ratio, verdict }) => [
  name,
  before.toFixed(1),
  after.toFixed(1),
  ratio.toFixed(2),
  verdict,
];

// The timed processes run alone, after the ones for the depths have ended.
const depths = await measureDepths();
const rounds = measureRounds();
const rows = compareRounds(rounds);
const chance = chanceOfFalseVerdict(rounds.length, rows.length);
const report = `${[
  `## ${runtime}, ${rounds.length} rounds`,
  "CPU nanoseconds for one operation, as medians.",
  table(["Case", "Before", "After", "Ratio", "Verdict"], rows.map(timeRow)),
  `Two equal versions would get a verdict somewhere in this table with a
chance of about ${Math.round(100 * chance)} in 100.`,
  `Blocks that can be stacked, lowest to highest of ${depthSamples} runs.`,
  table(["Block", "Before", "After"], depths),
].join("\n\n")}\n`;
console.log(report);
const { GITHUB_STEP_SUMMARY: summary } = process.env;
if (summary) appendFileSync(summary, report);
