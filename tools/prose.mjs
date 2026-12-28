// Runs the vendored prose linter on every Markdown file of the project.
// It walks the folder itself, so it also works on an export without Git.
import { spawnSync } from "node:child_process";
import { readdirSync } from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("..", import.meta.url));
const linter = join(
  root,
  ".claude/skills/humanized-prose-review/scripts/tell_lint.py",
);
const skipped = new Set(["node_modules", ".git", ".claude", ".agents"]);

const markdownIn = directory =>
  readdirSync(directory, { withFileTypes: true }).flatMap(entry => {
    const path = join(directory, entry.name);
    if (entry.isDirectory())
      return skipped.has(entry.name) ? [] : markdownIn(path);
    return entry.name.endsWith(".md") && !entry.name.endsWith(".local.md")
      ? [path]
      : [];
  });

const lint = (path, input) =>
  spawnSync("python3", [linter, path], { input, encoding: "utf8" });

const fail = message => {
  console.error(`prose: FAIL: ${message}`);
  process.exitCode = 1;
};

// The linter must still reject a known bad sentence and accept a plain one.
const bad = lint("-", "It is not just a tool, but a testament to the craft.\n");
const good = lint("-", "The parser reads one line.\n");
if (bad.status !== 1 || !bad.stdout.includes("BLOCK"))
  fail(`the linter accepted a known bad sentence: ${bad.stderr}`);
if (good.status !== 0) fail("the linter rejected a plain sentence");

const files = markdownIn(root);
if (files.length === 0) fail("no Markdown files found");
for (const path of files) {
  const { status, stdout, stderr } = lint(path);
  if (status === 0) continue;
  const blocking = stdout.split("\n").filter(line => line.includes("BLOCK"));
  fail(`${relative(root, path)}\n${blocking.join("\n")}${stderr}`);
}
if (!process.exitCode) console.log(`prose: ${files.length} files checked`);
