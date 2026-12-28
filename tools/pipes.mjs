// Check the sketch and its published examples with the same syntax rule.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import ts from "typescript";

const callsOnCalls = code => {
  const source = ts.createSourceFile(
    "example.ts",
    code,
    ts.ScriptTarget.Latest,
  );
  const lines = [];
  const pending = [source];
  while (pending.length) {
    const node = pending.pop();
    if (ts.isCallExpression(node) && ts.isCallExpression(node.expression)) {
      const { line } = source.getLineAndCharacterOfPosition(
        node.getStart(source),
      );
      lines.push(line + 1);
    }
    node.forEachChild(child => {
      pending.push(child);
    });
  }
  return lines;
};

assert.deepEqual(callsOnCalls("fixed(4)(total)"), [1]);
assert.deepEqual(callsOnCalls("pipe(total, fixed(4))"), []);

const check = (file, code, offset = 0) => {
  for (const line of callsOnCalls(code)) {
    console.error(
      `${file}:${line + offset}: name the step or use pipe(value, step)`,
    );
    process.exitCode = 1;
  }
};
for (const name of readdirSync("sketch/do")) {
  if (!/\.(ts|mjs)$/.test(name)) continue;
  const file = "sketch/do/" + name;
  check(file, readFileSync(file, "utf8"));
}
for (const file of ["README.md", "VISION.md", "sketch/do/README.md"]) {
  const text = readFileSync(file, "utf8");
  for (const block of text.matchAll(/^```(?:ts|js)\n([\s\S]*?)^```/gm))
    check(file, block[1], text.slice(0, block.index).split("\n").length);
}
