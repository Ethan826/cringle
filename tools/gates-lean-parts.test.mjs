// The final job of the Lean workflow reads what each part of the check of the
// draft model printed. These cases say what it accepts.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { YAML } from "bun";
import { root } from "./gates-helpers.mjs";
import { checkPlan, checkReports, partIds, readPlan } from "./lean-parts.mjs";

const plan = {
  mutants: ["loses an error", "resumes: too early", "the control"],
  searches: [
    { programs: 810, args: "3 wide" },
    { programs: 60_000, args: "60000 random 7 32" },
  ],
  comparisons: [{ runs: 8878, args: "6 answers" }],
};
const rejected = name =>
  `as named  ${name}: 810 programs, 17388 runs, 3 faults [C0]`;
const lines = [
  ...plan.mutants.map(rejected),
  "searched 3 wide: 810 programs, 17388 runs, 0 faults []",
  "searched 60000 random 7 32: 60000 programs, 9 traces over 30 events,"
    + " 0 faults []",
  "3 mutants",
  "compared 6 answers: 8878 runs, 0 differ",
];
const replaced = (index, ...others) => lines.toSpliced(index, 1, ...others);

test("lean parts: accepts a line for each entry of the lists", () => {
  assert.deepEqual(checkReports(plan, lines.join("\n")), []);
});
const refused = [
  [
    "a mutant without a line",
    replaced(1),
    ["mutant resumes: too early: 0 good lines, expected 1"],
  ],
  [
    "a mutant with two lines",
    [...lines, lines[0]],
    ["mutant loses an error: 2 good lines, expected 1"],
  ],
  [
    "a mutant that the wrong claims reject",
    replaced(2, "WRONG     the control: wanted NONE, 3 faults [C0]"),
    [
      "mutant the control: 0 good lines, expected 1",
      "WRONG     the control: wanted NONE, 3 faults [C0]",
    ],
  ],
  [
    "a mutant that nobody listed",
    [...lines, rejected("new")],
    [`not in the list: ${rejected("new")}`],
  ],
  [
    "a search with a fault",
    replaced(3, "searched 3 wide: 810 programs, 17388 runs, 2 faults [C5]"),
    [
      "search 3 wide: 0 good lines, expected 1",
      "not in the list: searched 3 wide: 810 programs, 17388 runs, 2 faults"
        + " [C5]",
    ],
  ],
  [
    "a search that lost a program",
    replaced(3, "searched 3 wide: 809 programs, 17388 runs, 0 faults []"),
    [
      "search 3 wide: 0 good lines, expected 1",
      "not in the list: searched 3 wide: 809 programs, 17388 runs, 0 faults"
        + " []",
    ],
  ],
  [
    "a comparison with a difference",
    replaced(6, "compared 6 answers: 8878 runs, 43 differ"),
    [
      "comparison 6 answers: 0 good lines, expected 1",
      "not in the list: compared 6 answers: 8878 runs, 43 differ",
    ],
  ],
  [
    "a comparison that lost a run",
    replaced(6, "compared 6 answers: 8877 runs, 0 differ"),
    [
      "comparison 6 answers: 0 good lines, expected 1",
      "not in the list: compared 6 answers: 8877 runs, 0 differ",
    ],
  ],
  [
    "a comparison without a line",
    replaced(6),
    ["comparison 6 answers: 0 good lines, expected 1"],
  ],
];
for (const [name, report, complaints] of refused)
  test(`lean parts: refuses ${name}`, () => {
    assert.deepEqual(checkReports(plan, report.join("\n")), complaints);
  });

const whole = readPlan();
test("lean parts: accepts the lists of the model", () => {
  assert.deepEqual(checkPlan(whole), []);
});
test("lean parts: refuses lists that lost an entry", () => {
  const mutants = whole.mutants.slice(1);
  const searches = whole.searches.slice(1);
  const comparisons = whole.comparisons.slice(1);
  assert.deepEqual(checkPlan({ mutants, searches, comparisons }), [
    "84 mutants, expected 85",
    "14 searches, expected 15",
    "8 comparisons, expected 9",
  ]);
});
test("lean parts: refuses a mutant that is listed twice", () => {
  const mutants = [...whole.mutants.slice(1), whole.mutants[1]];
  assert.deepEqual(checkPlan({ ...whole, mutants }), [
    "84 mutants, expected 85",
  ]);
});
test("lean parts: the workflow starts exactly the listed parts", () => {
  const file = join(root, ".github/workflows/lean.yml");
  const { jobs } = YAML.parse(readFileSync(file, "utf8"));
  assert.deepEqual(jobs.model.strategy.matrix.part, partIds);
});
test("lean parts: one push starts at most ten jobs at once", () => {
  const jobsOf = name => {
    const file = join(root, ".github/workflows", name);
    return YAML.parse(readFileSync(file, "utf8")).jobs;
  };
  const { part, whole } = jobsOf("search.yml");
  const { proofs, model, together } = jobsOf("lean.yml");
  assert.deepEqual([whole.needs, together.needs], ["part", "model"]);
  assert.equal(proofs.strategy, undefined);
  const { check, ...others } = jobsOf("check.yml");
  assert.deepEqual([check.strategy, others], [undefined, {}]);
  const most =
    part.strategy["max-parallel"] + model.strategy["max-parallel"] + 2;
  assert.ok(most <= 10, `${most} jobs`);
});

const model = join(root, "research/laws/tracked");
/** The modules that a script compiles, in order. */
const modulesOf = script => {
  const text = readFileSync(join(model, script), "utf8");
  const found = /^ *for module in (?:\$\{\*:-)?([\w ]+)\}?; do$/m.exec(text);
  assert.ok(found, `${script} has no list of modules`);
  return found[1].split(" ");
};
/** Each module that a listed one imports, but that is not listed before it. */
const missingFrom = modules =>
  modules.flatMap((name, index) => {
    const text = readFileSync(join(model, `${name}.lean`), "utf8");
    const imports = [...text.matchAll(/^import (\w+)$/gm)];
    const earlier = modules.slice(0, index);
    return imports
      .map(([, imported]) => imported)
      .filter(imported => !earlier.includes(imported))
      .map(imported => `${name} needs ${imported}`);
  });

test("lean modules: a list with a missing or late module is found", () => {
  assert.deepEqual(missingFrom(["Program", "Reading"]), []);
  assert.deepEqual(missingFrom(["Reading"]), ["Reading needs Program"]);
  assert.deepEqual(missingFrom(["Reading", "Program"]), [
    "Reading needs Program",
  ]);
});
for (const script of [
  "build.sh",
  "run.sh",
  "searches.sh",
  "compare/compare.sh",
]) {
  test(`lean modules: ${script} compiles each import first`, () => {
    assert.deepEqual(missingFrom(modulesOf(script)), []);
  });
}
