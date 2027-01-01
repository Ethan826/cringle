// The imports of one TypeScript file, as tools/layers.mjs reads them. Each
// import has the line where it starts, its kind and its path. The path is
// undefined when it is not a plain string: a text in quotes, or in backquotes
// without ${}.
//
// These count: import, import type, an import for its effect alone,
// export ... from, export * from, import("...") as a value and as a type,
// import x = require("..."), every call of require(...), declare module "..."
// and the comments /// <reference path> and /// <reference types>. A call
// counts as require(...) when the called expression is the name require
// once parentheses, a non-null mark and type assertions are taken away, as
// in (require)(...), require!(...) and (require as any)(...). The comment
// /// <reference lib> names a part of TypeScript and does not count, nor
// does a call such as module.require(...), (0, require)(...), a call of
// require through another name, require.call, createRequire or
// import.meta.require. tools/layers.mjs says so too. The compiler reads the
// reference comments only at the top of a file, and so does this module.
import ts from "typescript";

const plainText = node =>
  node !== undefined
  && (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node))
    ? node.text
    : undefined;
const typeText = ({ argument }) =>
  ts.isLiteralTypeNode(argument) ? plainText(argument.literal) : undefined;

/** The expression without parentheses, non-null marks and type assertions. */
const unwrapped = node =>
  ts.isParenthesizedExpression(node)
  || ts.isNonNullExpression(node)
  || ts.isAsExpression(node)
  || ts.isSatisfiesExpression(node)
  || ts.isTypeAssertionExpression(node)
    ? unwrapped(node.expression)
    : node;
const isRequire = node => {
  if (!ts.isCallExpression(node)) return false;
  const called = unwrapped(node.expression);
  return ts.isIdentifier(called) && called.text === "require";
};
const isDynamicImport = node =>
  ts.isCallExpression(node)
  && node.expression.kind === ts.SyntaxKind.ImportKeyword;

/** The path of the import that the node makes, in a list of one or none. */
const pathsAt = node => {
  if (ts.isImportDeclaration(node)) return [plainText(node.moduleSpecifier)];
  if (ts.isExportDeclaration(node))
    return node.moduleSpecifier === undefined
      ? []
      : [plainText(node.moduleSpecifier)];
  if (ts.isImportEqualsDeclaration(node))
    return ts.isExternalModuleReference(node.moduleReference)
      ? [plainText(node.moduleReference.expression)]
      : [];
  if (isRequire(node) || isDynamicImport(node))
    return [plainText(node.arguments[0])];
  if (ts.isImportTypeNode(node)) return [typeText(node)];
  return ts.isModuleDeclaration(node) && ts.isStringLiteral(node.name)
    ? [node.name.text]
    : [];
};

const nodesOf = source => {
  const nodes = [];
  const visit = node => {
    nodes.push(node);
    node.forEachChild(visit);
  };
  visit(source);
  return nodes;
};
const lineAt = (source, position) =>
  source.getLineAndCharacterOfPosition(position).line + 1;

/**
 * Every import of the file. The kind is "module" for code, "reference" for
 * /// <reference path> and "types" for /// <reference types>.
 */
export const importsIn = source => [
  ...source.referencedFiles.map(({ pos, fileName }) => ({
    kind: "reference",
    line: lineAt(source, pos),
    path: fileName,
  })),
  ...source.typeReferenceDirectives.map(({ pos, fileName }) => ({
    kind: "types",
    line: lineAt(source, pos),
    path: fileName,
  })),
  ...nodesOf(source).flatMap(node =>
    pathsAt(node).map(path => ({
      kind: "module",
      line: lineAt(source, node.getStart(source)),
      path,
    })),
  ),
];
