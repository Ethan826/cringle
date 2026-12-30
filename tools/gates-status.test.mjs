// Sentences that state how many things are proved, planted or open went stale
// while the thing they count changed. Each test counts it and reads the page.
// They cannot see a stale sentence in other words, or on another page.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./gates-helpers.mjs";

const tracked = "research/laws/tracked";
const read = path => readFileSync(join(root, path), "utf8");
/** A page on one line, so that a line break cannot hide a sentence. */
const page = path => read(path).replace(/\s+/g, " ");
const names =
  "No One Two Three Four Five Six Seven Eight Nine Ten Eleven Twelve".split(
    " ",
  );
const states = (path, sentence) =>
  assert.ok(page(path).includes(sentence), `${path} does not say: ${sentence}`);

const proved = readdirSync(join(root, tracked))
  .filter(name => name.endsWith(".lean"))
  .flatMap(name => [
    ...read(join(tracked, name)).matchAll(/^theorem \w+ : (C\d[a-z]?) :=/gm),
  ])
  .map(([, claim]) => claim)
  .sort();
const listed = `${proved.slice(0, -1).join(", ")} and ${proved.at(-1)}`;

test("status: the pages name the claims that Lean proves", () => {
  assert.ok(proved.length > 0);
  const rows = page("docs/evidence.md").matchAll(
    /\| (C\d[a-z]?)\. [^|]*\|[^|]*\|[^|]*\|[^|]*\| \[Proved\]/g,
  );
  assert.deepEqual([...rows].map(([, claim]) => claim).sort(), proved);
  const claims = `${listed} are proved`;
  states("docs/evidence.md", `Of these claims, ${claims}`);
  states("docs/plan.md", claims);
  states(join(tracked, "README.md"), `**${claims}`);
  const borrowed = ["C1a", "C2a", "C2b", "C3", "C4"];
  const without = borrowed.filter(claim => !proved.includes(claim));
  const open = without.length ? without.join(" and ") : "none";
  states("docs/evidence.md", `Of these five, no proof yet: ${open}.`);
  states("README.md", `${names[proved.length]} claims about the current`);
  states("README.md", `${names[proved.length]} of them have a proof`);
});

test("status: the front page counts the open findings", () => {
  const open = read("docs/findings.md").match(/^### F\d+\. .* Open\.$/gm) ?? [];
  const count = names[open.length].toLowerCase();
  const noun = open.length === 1 ? "open defect" : "open defects";
  states("README.md", `with ${count} [${noun}](docs/findings.md)`);
});

test("status: the page about the model counts the planted mistakes", () => {
  const lines = read(join(tracked, "mutants.txt")).trim().split("\n");
  const mistakes = lines.filter(line => !line.includes("|CONTROL,"));
  assert.equal(mistakes.length, lines.length - 1);
  const twice = mistakes.filter(line => line.includes("in both files|"));
  const path = join(tracked, "README.md");
  states(path, `has ${mistakes.length} planted mistakes`);
  states(path, `${twice.length} of the lines plant the same mistake`);
});
