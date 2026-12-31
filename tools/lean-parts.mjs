// The check of the draft Lean model in parts, and the check that the parts
// together did all of it. .github/workflows/lean.yml uses it.
// Usage: bun tools/lean-parts.mjs run PART
//        bun tools/lean-parts.mjs join FOLDER
//
// `searches` runs every search of searches.txt, which must find no fault.
// `comparison` runs every set of compare/comparisons.txt on the prototype and
// on the model, which must agree.
// `mutants-0` to `mutants-3` share the lines of mutants.txt. Each line plants
// one mistake, and exactly the claims that it names must reject it. `join`
// needs one good line for each mutant, search and comparison. It reads the
// lists from the same files, so it also compares their lengths with the numbers
// below. It cannot see that one line of a list replaced another.
// tools/gates-lean-parts.test.mjs holds the cases.
import { spawnSync } from "node:child_process";
import {
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { resultOf } from "./gate.mjs";

const model = join(import.meta.dirname, "../research/laws/tracked");
const shares = 4;
/** One of these mutants is the control. */
const expectedMutants = 100;
const expectedSearches = 16;
const expectedComparisons = 10;
const searchPart = "searches";
const comparisonPart = "comparison";
const mutantPart = index => `mutants-${index}`;
export const partIds = [
  searchPart,
  comparisonPart,
  ...Array.from({ length: shares }, (_, index) => mutantPart(index)),
];

const linesOf = text => text.split("\n").filter(line => line !== "");
const linesIn = name => linesOf(readFileSync(join(model, name), "utf8"));
/** The name is the fourth field of a mutant. */
const nameOf = line => line.split("|")[3];
/** Every mutant by name, and each search and comparison with its size. */
export const readPlan = () => ({
  mutants: linesIn("mutants.txt").map(nameOf),
  searches: linesIn("searches.txt").map(line => {
    const [programs, args] = line.split("|");
    return { programs: Number(programs), args };
  }),
  comparisons: linesIn("compare/comparisons.txt").map(line => {
    const [runs, args] = line.split("|");
    return { runs: Number(runs), args };
  }),
});

const mutantStart = "as named  ";
const isMutantLine = name => line => {
  const start = `${mutantStart}${name}: `;
  return (
    line.startsWith(start) && /^\d+ programs,/.test(line.slice(start.length))
  );
};
const isSearchLine =
  ({ programs, args }) =>
  line =>
    line.startsWith(`searched ${args}: ${programs} programs, `)
    && line.endsWith(", 0 faults []");

const isComparisonLine =
  ({ runs, args }) =>
  line =>
    line === `compared ${args}: ${runs} runs, 0 differ`;

/** Why the lists are not the ones that we mean to check. */
export const checkPlan = ({ mutants, searches, comparisons }) => {
  const argsOf = list => new Set(list.map(({ args }) => args)).size;
  const counts = [
    ["mutants", new Set(mutants).size, expectedMutants],
    ["searches", argsOf(searches), expectedSearches],
    ["comparisons", argsOf(comparisons), expectedComparisons],
  ];
  return counts.flatMap(([name, count, expected]) =>
    count === expected ? [] : [`${count} ${name}, expected ${expected}`],
  );
};

/** Every reason to refuse the lines that all the parts printed. */
export const checkReports = ({ mutants, searches, comparisons }, text) => {
  const lines = linesOf(text).filter(line => !/^\d+ mutants$/.test(line));
  const wanted = [
    ...mutants.map(name => [`mutant ${name}`, isMutantLine(name)]),
    ...searches.map(each => [`search ${each.args}`, isSearchLine(each)]),
    ...comparisons.map(each => [
      `comparison ${each.args}`,
      isComparisonLine(each),
    ]),
  ];
  const missing = wanted.flatMap(([name, isGood]) => {
    const count = lines.filter(isGood).length;
    return count === 1 ? [] : [`${name}: ${count} good lines, expected 1`];
  });
  const isListed = line => wanted.some(([, isGood]) => isGood(line));
  const others = lines
    .filter(line => !isListed(line))
    .map(line =>
      /^(as named|searched|compared) /.test(line)
        ? `not in the list: ${line}`
        : line,
    );
  return [...missing, ...others];
};

const runScript = (script, ...args) => {
  const { status, error } = spawnSync("sh", [join(model, script), ...args], {
    stdio: "inherit",
  });
  if (error) throw error;
  return status ?? 1;
};
const runMutants = share => {
  const folder = mkdtempSync(join(tmpdir(), "cringle-share-"));
  try {
    const own = linesIn("mutants.txt").filter((_, n) => n % shares === share);
    const file = join(folder, "mutants.txt");
    writeFileSync(file, `${own.join("\n")}\n`);
    return runScript("mutants.sh", file);
  } finally {
    rmSync(folder, { recursive: true });
  }
};
const runPart = id => {
  if (!partIds.includes(id)) throw Error(`${id} is not a listed part`);
  if (id === searchPart) return runScript("searches.sh");
  if (id === comparisonPart) return runScript("compare/compare.sh");
  return runMutants(partIds.indexOf(id) - partIds.indexOf(mutantPart(0)));
};
const joinParts = folder => {
  const text = readdirSync(folder)
    .map(file => readFileSync(join(folder, file), "utf8"))
    .join("\n");
  const plan = readPlan();
  const { status, stdout, stderr } = resultOf(
    "lean parts",
    [...checkPlan(plan), ...checkReports(plan, text)],
    `${plan.mutants.length} mutants, ${plan.searches.length} searches and `
      + `${plan.comparisons.length} comparisons`,
  );
  process.stdout.write(stdout);
  process.stderr.write(stderr);
  return status;
};

if (import.meta.main) {
  const [command, target] = process.argv.slice(2);
  const commands = { run: runPart, join: joinParts };
  if (!Object.hasOwn(commands, command) || !target)
    throw Error("usage: bun tools/lean-parts.mjs run PART | join FOLDER");
  process.exitCode = commands[command](target);
}
