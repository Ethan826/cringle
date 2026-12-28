// Only the file that declares a tagged type may write or read its tag. Other
// files use its constructors and predicates. Usage: bun tools/tags.mjs FOLDER...
// It asks the compiler where a tag was declared. Where the compiler cannot say,
// as for a value of type unknown, a file that declares some tag is trusted. It
// cannot see a computed name.
import { readdirSync } from "node:fs";
import { join } from "node:path";
import ts from "typescript";

const tagName = "_tag";
const nodesOf = source => {
  const nodes = [];
  const visit = node => {
    nodes.push(node);
    node.forEachChild(visit);
  };
  visit(source);
  return nodes;
};
const isTag = name => name !== undefined && name.text === tagName;
const isDeclaration = node => ts.isPropertySignature(node) && isTag(node.name);
const isInTest = node =>
  ts.isBinaryExpression(node)
  && node.operatorToken.kind === ts.SyntaxKind.InKeyword
  && isTag(node.left);

const propertyOf = type => type?.getProperty(tagName);
/** The type that a use of the tag looks at, or undefined if it is no use. */
const lookedAt = checker => node => {
  if (ts.isPropertyAssignment(node) && isTag(node.name))
    return { type: checker.getContextualType(node.parent) };
  if (ts.isPropertyAccessExpression(node) && isTag(node.name))
    return { type: checker.getTypeAtLocation(node.expression) };
  if (ts.isElementAccessExpression(node) && isTag(node.argumentExpression))
    return { type: checker.getTypeAtLocation(node.expression) };
  if (ts.isBindingElement(node) && isTag(node.propertyName ?? node.name))
    return { type: checker.getTypeAtLocation(node.parent) };
  return isInTest(node)
    ? { type: checker.getTypeAtLocation(node.right) }
    : undefined;
};

const folders = process.argv.slice(2);
const isChecked = name => name.endsWith(".ts") && !name.endsWith(".types.ts");
const filesIn = folder =>
  readdirSync(folder, { recursive: true })
    .filter(isChecked)
    .map(name => join(folder, name));
const fail = message => {
  console.error(`tags: FAIL: ${message}`);
  process.exitCode = 1;
};

if (folders.length === 0) fail("name at least one folder");
const groups = folders.map(folder => ({ folder, files: filesIn(folder) }));
for (const { folder, files } of groups)
  if (files.length === 0) fail(`${folder} has no files to check`);
const files = groups.flatMap(group => group.files);
const program = ts.createProgram(files, {
  strict: true,
  noEmit: true,
  allowImportingTsExtensions: true,
  target: ts.ScriptTarget.ES2024,
  module: ts.ModuleKind.NodeNext,
  types: [],
});
const lookAt = lookedAt(program.getTypeChecker());
for (const file of files) {
  const source = program.getSourceFile(file);
  const nodes = nodesOf(source);
  const isOwner = nodes.some(isDeclaration);
  for (const node of nodes) {
    const use = lookAt(node);
    if (use === undefined) continue;
    const declared = propertyOf(use.type)?.declarations ?? [];
    const isForeign = declared.some(each => each.getSourceFile() !== source);
    if (isOwner && !isForeign) continue;
    const { line } = source.getLineAndCharacterOfPosition(node.getStart());
    fail(`${file}:${line + 1}: use a constructor or predicate`);
  }
}
if (!process.exitCode) console.log(`tags: ${files.length} files checked`);
