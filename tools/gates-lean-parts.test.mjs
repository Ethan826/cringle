// The final job of the Lean workflow reads what each part of the check of the
// draft model printed. These cases say what it accepts.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { gzipSync } from "node:zlib";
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
    "99 mutants, expected 100",
    "15 searches, expected 16",
    "9 comparisons, expected 10",
  ]);
});
test("lean parts: refuses a mutant that is listed twice", () => {
  const mutants = [...whole.mutants.slice(1), whole.mutants[1]];
  assert.deepEqual(checkPlan({ ...whole, mutants }), [
    "99 mutants, expected 100",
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

const workflowOf = name =>
  YAML.parse(readFileSync(join(root, ".github/workflows", name), "utf8"));
const unpackStep = workflowOf("proof.yml").jobs.draft.steps.find(
  ({ name }) => name === "Unpack the draft",
);
/** Runs the step in an empty copy of the folder, and reads what it wrote. */
const unpack = ({ name = "Draft", modules = "Program", text = "-- a\n" }) => {
  const folder = mkdtempSync(join(tmpdir(), "cringle-draft-"));
  mkdirSync(join(folder, "research/laws/tracked"), { recursive: true });
  writeFileSync(join(folder, "research/laws/tracked/Step.lean"), "-- b\n");
  const SOURCE = gzipSync(text).toString("base64");
  const env = { ...process.env, NAME: name, MODULES: modules, SOURCE };
  const { status } = spawnSync("bash", ["-e", "-c", unpackStep.run], {
    cwd: folder,
    env,
  });
  const file = join(folder, "research/laws/tracked", `${name}.lean`);
  const written = status === 0 ? readFileSync(file, "utf8") : undefined;
  rmSync(folder, { recursive: true });
  return written;
};
test("proof workflow: it unpacks a draft, and refuses other names", () => {
  const text = "theorem a : True := ⟨⟩\n";
  assert.equal(unpack({ text, modules: "Program Machine" }), text);
  assert.equal(unpack({ name: "../Draft" }), undefined);
  assert.equal(unpack({ modules: "Program;ls" }), undefined);
  assert.equal(unpack({ modules: "" }), undefined);
  assert.equal(unpack({ name: "Step" }), undefined);
});
test("proof workflow: it uses the Lean of the other workflow", () => {
  const digests = ["proof.yml", "lean.yml"].map(
    name => workflowOf(name).env.LEAN_SHA256,
  );
  assert.equal(digests[0], digests[1]);
  assert.deepEqual(Object.keys(workflowOf("proof.yml").on), [
    "workflow_dispatch",
  ]);
});
