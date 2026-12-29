// The final job of the search workflow reads what each part printed. These
// cases say what it accepts, and name every complaint in full.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { YAML } from "bun";
import { root } from "./gates-helpers.mjs";
import { checkOutputs, parts, programCounts } from "./search-parts.mjs";

const quarter = programCounts.closing / 4;
const programsOf = ({ args: [name, limit, , share] }) =>
  share ? quarter : (programCounts[name] ?? Number(limit));
const outputOf = (part, programs = programsOf(part), failures = 0) => {
  const [name, limit, , share] = part.args;
  const isRandom = programCounts[name] === undefined;
  const bounds = isRandom ? ", seed 20261227" : ` up to size ${limit}`;
  return [
    `${name}: ${programs} programs${bounds}${share ? `, part ${share}` : ""}`
      + `, ${programs * 2} runs`,
    'reached: {"Done":1}',
    `${failures} disagreements or broken invariants`,
    "",
  ].join("\n");
};
const complete = () =>
  Object.fromEntries(parts.map(part => [part.id, outputOf(part)]));
const partOf = id => parts.find(part => part.id === id);

test("search parts: accepts one good output for each part", () => {
  assert.deepEqual(checkOutputs(complete()), []);
});

const withOutput = (id, text) => ({ ...complete(), [id]: text });
const { deep: _, ...withoutDeep } = complete();
const refused = [
  ["no output at all", {}, parts.map(({ id }) => `${id}: no output`)],
  ["a missing part", withoutDeep, ["deep: no output"]],
  [
    "a part that nobody listed",
    withOutput("extra", outputOf(partOf("deep"))),
    ["extra: not a listed part"],
  ],
  [
    "a part that did the work of another",
    withOutput("closing-1", outputOf(partOf("closing-0"))),
    ['closing-1: expected the report of "closing 6 5 1/4"'],
  ],
  [
    "a lost program",
    withOutput("wide", outputOf(partOf("wide"), 395_509)),
    ["wide: 395509 programs, expected 395510"],
  ],
  [
    "a lost program in one quarter",
    withOutput("closing-3", outputOf(partOf("closing-3"), quarter - 1)),
    ["closing: 788199 programs, expected 788200"],
  ],
  [
    "a disagreement",
    withOutput("deep", outputOf(partOf("deep"), 33_390, 2)),
    ["deep: did not report 0 disagreements"],
  ],
  [
    "an output that stops early",
    withOutput("deep", outputOf(partOf("deep")).split("\n")[0]),
    ["deep: did not report 0 disagreements"],
  ],
];
for (const [name, outputs, complaints] of refused)
  test(`search parts: refuses ${name}`, () => {
    assert.deepEqual(checkOutputs(outputs), complaints);
  });

test("search parts: cover the same searches as bun run search:full", () => {
  const { scripts } = JSON.parse(
    readFileSync(join(root, "package.json"), "utf8"),
  );
  const local = scripts["search:full"].split(" && ").sort();
  const hosted = parts.map(
    ({ runtime, args: [name, limit] }) =>
      `${runtime} sketch/tracked/search/search.mjs ${name} ${limit}`,
  );
  assert.deepEqual([...new Set(hosted)].sort(), local);
  const shares = parts.flatMap(({ args }) => args.slice(3));
  assert.deepEqual(shares, ["0/4", "1/4", "2/4", "3/4"]);
});

test("search parts: the workflow starts exactly the listed parts", () => {
  const file = join(root, ".github/workflows/search.yml");
  const { jobs } = YAML.parse(readFileSync(file, "utf8"));
  assert.deepEqual(
    jobs.part.strategy.matrix.part,
    parts.map(({ id }) => id),
  );
});
