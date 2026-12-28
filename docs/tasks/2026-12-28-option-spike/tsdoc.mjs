// Every exported declaration, each overload and each private type has a TSDoc
// comment with text. Usage: bun tools/tsdoc.mjs FOLDER...
// It cannot tell whether a comment is true, and it does not see re-exports.
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import ts from "typescript";

const isExported = node =>
  ts.canHaveModifiers(node)
  && ts
    .getModifiers(node)
    ?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword);
const isType = node =>
  ts.isTypeAliasDeclaration(node) || ts.isInterfaceDeclaration(node);
// The implementation behind overloads is not visible to callers.
const isHidden = (node, statements) =>
  ts.isFunctionDeclaration(node)
  && node.body !== undefined
  && statements.some(
    other =>
      ts.isFunctionDeclaration(other)
      && other.body === undefined
      && other.name?.text === node.name?.text,
  );
const hasText = node =>
  ts
    .getJSDocCommentsAndTags(node)
    .some(doc => (ts.getTextOfJSDocComment(doc.comment) ?? "").trim() !== "");

const fail = message => {
  console.error(`tsdoc: FAIL: ${message}`);
  process.exitCode = 1;
};
const folders = process.argv.slice(2);
if (folders.length === 0) fail("name at least one folder");
let checked = 0;
for (const folder of folders) {
  const files = readdirSync(folder, { recursive: true }).filter(name =>
    name.endsWith(".ts"),
  );
  if (files.length === 0) fail(`${folder} has no files to check`);
  for (const name of files) {
    const path = join(folder, name);
    const text = readFileSync(path, "utf8");
    const source = ts.createSourceFile(
      path,
      text,
      ts.ScriptTarget.Latest,
      true,
    );
    for (const node of source.statements) {
      if (!isExported(node) && !isType(node)) continue;
      if (isHidden(node, source.statements)) continue;
      checked += 1;
      const { line } = source.getLineAndCharacterOfPosition(node.getStart());
      if (!hasText(node)) fail(`${path}:${line + 1}: write a TSDoc comment`);
    }
  }
}
if (!process.exitCode) console.log(`tsdoc: ${checked} declarations checked`);
