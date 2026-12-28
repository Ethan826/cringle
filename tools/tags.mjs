// Only the file that declares a tagged type may write or read its tag. Other
// files use its constructors and predicates. Decides on the syntax tree.
// It cannot see a tag reached through a computed name or a copied variable.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import ts from "typescript";

const tagName = "_tag";
const directory = "sketch/tracked/";

const nodesOf = source => {
  const nodes = [];
  const visit = node => {
    nodes.push(node);
    node.forEachChild(visit);
  };
  visit(source);
  return nodes;
};
const isTagName = name => name !== undefined && name.text === tagName;
const isDeclaration = node =>
  ts.isPropertySignature(node) && isTagName(node.name);
const isLeak = node =>
  (ts.isPropertyAssignment(node) && isTagName(node.name))
  || (ts.isPropertyAccessExpression(node) && isTagName(node.name))
  || (ts.isElementAccessExpression(node) && isTagName(node.argumentExpression))
  || (ts.isBindingElement(node) && isTagName(node.propertyName ?? node.name))
  || (ts.isBinaryExpression(node)
    && node.operatorToken.kind === ts.SyntaxKind.InKeyword
    && isTagName(node.left));

const leakLines = code => {
  const source = ts.createSourceFile("file.ts", code, ts.ScriptTarget.Latest);
  const nodes = nodesOf(source);
  if (nodes.some(isDeclaration)) return [];
  return nodes
    .filter(isLeak)
    .map(node => source.getLineAndCharacterOfPosition(node.getStart(source)))
    .map(({ line }) => line + 1);
};

for (const leak of [
  "const x = { _tag: 'None' }",
  "x._tag === 'None'",
  "x['_tag']",
  "'_tag' in x",
  "const { _tag } = x",
  "const { _tag: tag } = x",
])
  assert.deepEqual(leakLines(leak), [1], leak);
assert.deepEqual(leakLines("isTagged(x, 'None') // x._tag"), []);
assert.deepEqual(
  leakLines("type N = { _tag: 'None' }\nconst n: N = { _tag: 'None' }"),
  [],
);

const isChecked = name => name.endsWith(".ts") && !name.endsWith(".types.ts");
const files = readdirSync(directory).filter(isChecked);
assert.ok(files.length > 0, "no files to check");
for (const name of files)
  for (const line of leakLines(readFileSync(directory + name, "utf8"))) {
    console.error(
      `${directory}${name}:${line}: use a constructor or predicate`,
    );
    process.exitCode = 1;
  }
if (!process.exitCode) console.log(`tags: ${files.length} files checked`);
