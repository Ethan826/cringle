// Only the file that declares a tagged type may write or read its tag. Other
// files use its constructors and predicates.
// Usage: bun tools/tags.mjs FOLDER...
//
// The gate refuses a read of _tag as a property, an element, through optional
// chaining, as a destructured name or in an `in` test, and an object written
// with _tag, also in shorthand. It asks the compiler for the value of each key,
// so "_tag", ("_tag"), "_tag" as const and a constant that holds "_tag" are
// all the tag. It asks the compiler where the tag of each member of a union
// was declared, so a file that declares its own tagged type may still not
// touch the tag of another file. A tag in an assignment pattern, such as
// ({ _tag: t } = x), is refused in every file, even the file's own tag,
// because the gate cannot check nested patterns. A variable that is named _tag
// is no use of the tag, nor is [_tag] or ..._tag in a destructuring.
//
// It cannot see a key whose type is wider than the text "_tag", such as a
// key of type string. Where the compiler cannot say where a tag was declared,
// as for a value of type unknown, a file that declares some tag is trusted.
// tools/gates.test.mjs holds the cases.
import { readdirSync, statSync } from "node:fs";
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
/** A key whose type is the text "_tag", however the key is written. */
const isTagKey = (checker, node) => {
  const type = checker.getTypeAtLocation(node);
  return type.isStringLiteral() && type.value === tagName;
};
/** The name of a property: _tag, "_tag" or a key in brackets. */
const isTagName = (checker, name) =>
  ts.isComputedPropertyName(name)
    ? isTagKey(checker, name.expression)
    : name.text === tagName;
const isDeclaration = checker => node =>
  ts.isPropertySignature(node) && isTagName(checker, node.name);
const isBinary = (node, kind) =>
  ts.isBinaryExpression(node) && node.operatorToken.kind === kind;
const isInTest = (checker, node) =>
  isBinary(node, ts.SyntaxKind.InKeyword) && isTagKey(checker, node.left);
const isWritten = (checker, node) =>
  (ts.isPropertyAssignment(node) || ts.isShorthandPropertyAssignment(node))
  && isTagName(checker, node.name);
/** A name that takes a property out of an object, unlike ...rest or [first]. */
const isSelected = (checker, node) =>
  ts.isBindingElement(node)
  && ts.isObjectBindingPattern(node.parent)
  && node.dotDotDotToken === undefined
  && isTagName(checker, node.propertyName ?? node.name);

const isLoopTarget = (node, parent) =>
  (ts.isForOfStatement(parent) || ts.isForInStatement(parent))
  && parent.initializer === node;
const isAssigned = (node, parent) =>
  isBinary(parent, ts.SyntaxKind.EqualsToken) && parent.left === node;
const isWrapper = parent =>
  ts.isParenthesizedExpression(parent)
  || ts.isPropertyAssignment(parent)
  || ts.isSpreadElement(parent)
  || ts.isSpreadAssignment(parent)
  || ts.isArrayLiteralExpression(parent)
  || ts.isObjectLiteralExpression(parent);
/** Whether a literal takes a value apart, as in ({ _tag: tag } = value). */
const isPattern = node =>
  isAssigned(node, node.parent)
  || isLoopTarget(node, node.parent)
  || (isWrapper(node.parent) && isPattern(node.parent));

/** The type that a use of the tag looks at, or undefined if it is no use. */
const lookedAt = checker => node => {
  if (isWritten(checker, node))
    return isPattern(node.parent)
      ? { isRefused: true }
      : { type: checker.getContextualType(node.parent) };
  if (ts.isPropertyAccessExpression(node) && isTagName(checker, node.name))
    return { type: checker.getTypeAtLocation(node.expression) };
  if (
    ts.isElementAccessExpression(node)
    && isTagKey(checker, node.argumentExpression)
  )
    return { type: checker.getTypeAtLocation(node.expression) };
  if (isSelected(checker, node))
    return { type: checker.getTypeAtLocation(node.parent) };
  return isInTest(checker, node)
    ? { type: checker.getTypeAtLocation(node.right) }
    : undefined;
};
/** Each type in a union by itself, since one of them may lack the tag. */
const membersOf = checker => type => {
  const apparent = checker.getApparentType(type);
  return apparent.isUnion()
    ? apparent.types.flatMap(membersOf(checker))
    : [apparent];
};
/** The declarations of the tag on a type, empty when the type has none. */
const tagDeclarations = (checker, type) =>
  type === undefined
    ? []
    : membersOf(checker)(type).flatMap(
        member => member.getProperty(tagName)?.declarations ?? [],
      );

const fail = message => {
  console.error(`tags: FAIL: ${message}`);
  process.exitCode = 1;
};
const isFolder = path =>
  statSync(path, { throwIfNoEntry: false })?.isDirectory();
const isChecked = name => name.endsWith(".ts") && !name.endsWith(".types.ts");
/** The checked files in a folder and below it, or none if it is no folder. */
const filesIn = folder => {
  if (!isFolder(folder)) {
    fail(`${folder} is not a folder`);
    return [];
  }
  const files = readdirSync(folder, { recursive: true, withFileTypes: true })
    .filter(entry => entry.isFile() && isChecked(entry.name))
    .map(entry => join(entry.parentPath, entry.name));
  if (files.length === 0) fail(`${folder} has no files to check`);
  return files;
};

const folders = process.argv.slice(2);
if (folders.length === 0) fail("name at least one folder");
const files = folders.flatMap(filesIn);
const program = ts.createProgram(files, {
  strict: true,
  noEmit: true,
  allowImportingTsExtensions: true,
  target: ts.ScriptTarget.ES2024,
  module: ts.ModuleKind.NodeNext,
  types: [],
});
const checker = program.getTypeChecker();
const lookAt = lookedAt(checker);
for (const file of files) {
  const source = program.getSourceFile(file);
  const nodes = nodesOf(source);
  const isOwner = nodes.some(isDeclaration(checker));
  for (const node of nodes) {
    const use = lookAt(node);
    if (use === undefined) continue;
    const declared = tagDeclarations(checker, use.type);
    const isForeign = declared.some(each => each.getSourceFile() !== source);
    if (isOwner && !isForeign && !use.isRefused) continue;
    const { line } = source.getLineAndCharacterOfPosition(node.getStart());
    fail(`${file}:${line + 1}: use a constructor or predicate`);
  }
}
if (!process.exitCode) console.log(`tags: ${files.length} files checked`);
