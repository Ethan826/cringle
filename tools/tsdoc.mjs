// Every exported declaration, each overload and each type has a TSDoc comment
// with text. Usage: bun tools/tsdoc.mjs FOLDER...
// The gate looks at the declarations at the top of each file, and at type
// aliases and interfaces at any depth, such as a type inside a function.
// A declaration counts as exported when it has the export keyword, when a
// local export { name } or export { name as other } lists it, or when
// export default names it. A const may take a value apart, as in
// const { a: [, f] } = value, and each name in the pattern counts. One
// comment on the const covers all the names it declares. An export default
// of an expression needs a comment of its own. It cannot tell whether a
// comment is true, and it does not see a re-export from another file, an
// export default of a name that another file declares, or a line comment
// between the TSDoc and the declaration. It does not look inside a
// namespace, apart from the types there. tools/gates-tsdoc.test.mjs holds the
// cases that must fail.
import { readFileSync } from "node:fs";
import ts from "typescript";
import { filesInEach, resultOf, runAsCommand } from "./gate.mjs";

const isExported = node =>
  ts.canHaveModifiers(node)
  && ts
    .getModifiers(node)
    ?.some(({ kind }) => kind === ts.SyntaxKind.ExportKeyword);
const isType = node =>
  ts.isTypeAliasDeclaration(node) || ts.isInterfaceDeclaration(node);
/** The implementation behind overloads, which callers cannot see. */
const isHidden = (node, statements) =>
  ts.isFunctionDeclaration(node)
  && node.body !== undefined
  && statements.some(
    other =>
      ts.isFunctionDeclaration(other)
      && other.body === undefined
      && other.name?.text === node.name?.text,
  );
const isDocumented = node =>
  ts
    .getJSDocCommentsAndTags(node)
    .some(doc => (ts.getTextOfJSDocComment(doc.comment) ?? "").trim() !== "");
/** The names that export { name } and export default name give away. */
const namesListedBy = node => {
  if (ts.isExportAssignment(node))
    return ts.isIdentifier(node.expression) ? [node.expression.text] : [];
  const isLocal =
    ts.isExportDeclaration(node)
    && node.moduleSpecifier === undefined
    && node.exportClause !== undefined
    && ts.isNamedExports(node.exportClause);
  return isLocal
    ? node.exportClause.elements.map(
        ({ name, propertyName }) => (propertyName ?? name).text,
      )
    : [];
};
/** The names in a variable's name, which may take a value apart. */
const namesIn = name =>
  ts.isIdentifier(name)
    ? [name.text]
    : name.elements
        .filter(ts.isBindingElement)
        .flatMap(element => namesIn(element.name));
const namesDeclaredBy = node =>
  ts.isVariableStatement(node)
    ? node.declarationList.declarations.flatMap(({ name }) => namesIn(name))
    : [node.name?.text];
const isUnnamedDefault = node =>
  ts.isExportAssignment(node) && !ts.isIdentifier(node.expression);
/** True for a declaration that needs a comment. */
const needsComment = statements => {
  const listed = new Set(statements.flatMap(namesListedBy));
  const isListed = node => namesDeclaredBy(node).some(name => listed.has(name));
  const isPublic = node =>
    isExported(node) || isListed(node) || isUnnamedDefault(node);
  return node =>
    (isPublic(node) || isType(node)) && !isHidden(node, statements);
};

/** The types declared below a statement, at any depth. */
const typesInside = statement => {
  const types = [];
  const visit = node => {
    if (isType(node)) types.push(node);
    node.forEachChild(visit);
  };
  statement.forEachChild(visit);
  return types;
};
/** The declarations of a file that need a comment, and those without one. */
const checkFile = path => {
  const text = readFileSync(path, "utf8");
  const source = ts.createSourceFile(path, text, ts.ScriptTarget.Latest, true);
  const declarations = [
    ...source.statements.filter(needsComment(source.statements)),
    ...source.statements.flatMap(typesInside),
  ];
  const failures = declarations
    .filter(node => !isDocumented(node))
    .map(node => {
      const { line } = source.getLineAndCharacterOfPosition(node.getStart());
      return `${path}:${line + 1}: write a TSDoc comment`;
    });
  return { count: declarations.length, failures };
};

const isChecked = name => name.endsWith(".ts");
/** The exit code and output of the gate on the folders. */
export const checkTsdoc = folders => {
  const { files, failures } = filesInEach(folders, isChecked);
  const checked = files.map(checkFile);
  const total = checked.reduce((sum, { count }) => sum + count, 0);
  return resultOf(
    "tsdoc",
    [...failures, ...checked.flatMap(each => each.failures)],
    `${total} declarations checked`,
  );
};

if (import.meta.main) runAsCommand(checkTsdoc);
