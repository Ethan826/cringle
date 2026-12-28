// Each case breaks one thing in a small copy and expects exactly that report.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import {
  mkdirSync,
  mkdtempSync,
  rmSync,
  symlinkSync,
  unlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { inspectSkills } from "./skills.mjs";

const text = "a skill\n";
const sha = createHash("sha256").update(text).digest("hex");

const writeManifest = (root, files) =>
  writeFileSync(
    join(root, ".claude/skills/VENDORED.json"),
    JSON.stringify({ files }),
  );

const fixture = t => {
  const root = mkdtempSync(join(tmpdir(), "cringle-skills-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  mkdirSync(join(root, ".claude/skills/one"), { recursive: true });
  mkdirSync(join(root, ".agents"));
  symlinkSync("../.claude/skills", join(root, ".agents/skills"));
  writeFileSync(join(root, ".claude/skills/one/SKILL.md"), text);
  writeManifest(root, { "one/SKILL.md": sha });
  return root;
};

const cases = [
  ["a clean copy passes", () => {}, []],
  [
    "an edited file",
    root => writeFileSync(join(root, ".claude/skills/one/SKILL.md"), "x"),
    ["changed: one/SKILL.md"],
  ],
  [
    "a missing file",
    root => unlinkSync(join(root, ".claude/skills/one/SKILL.md")),
    ["missing: one/SKILL.md"],
  ],
  [
    "an extra file",
    root => writeFileSync(join(root, ".claude/skills/one/extra.md"), text),
    ["not in the manifest: one/extra.md"],
  ],
  [
    "a linked file",
    root => symlinkSync("SKILL.md", join(root, ".claude/skills/one/link.md")),
    ["not a regular file: one/link.md"],
  ],
  [
    "a Codex link to somewhere else",
    root => {
      unlinkSync(join(root, ".agents/skills"));
      symlinkSync("../elsewhere", join(root, ".agents/skills"));
    },
    [".agents/skills must link to ../.claude/skills"],
  ],
  [
    "an empty manifest",
    root => {
      unlinkSync(join(root, ".claude/skills/one/SKILL.md"));
      writeManifest(root, {});
    },
    ["the manifest lists no files"],
  ],
];

for (const [name, change, problems] of cases)
  test(name, t => {
    const root = fixture(t);
    change(root);
    assert.deepEqual(inspectSkills(root).problems, problems);
  });
