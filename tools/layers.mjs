// The layers of the library: each file is in generic, data, program or run,
// and imports only its own layer and the layers before it in that list.
// Usage: bun tools/layers.mjs FOLDER
//
// Beside the four folders, only tsconfig.json may be in the folder. A layer
// holds .ts files and no folder, and nothing is a symbolic link. The name of
// a file in a layer has only the letters a to z and A to Z, digits, - _ and
// the dot. The gate does not read or count an entry that breaks these rules.
// No files import each other, directly or through others, and no file
// imports itself. An import is a relative path, in a plain string, to a .ts
// file that the scan of the folder accepted, with exactly that name, capital
// letters included. An import of an entry that the scan refused, or of a
// path below one, gives no further line. The path is the shortest one from
// the importing file, such as ./option-core.ts or ../generic/pipe.ts, and
// only /// <reference path> may leave out the ./. So a package or a module
// of Node such as node:fs fails, and so do /// <reference types>,
// ../../src/data/option.ts and an absolute reference path. The gate first
// applies join of node:path to the folder that it is given, takes away a
// slash at its end, and uses only the result. So missing/../src reads src,
// link/ is the link itself, and a path that names no folder fails. A file in
// data belongs to the type that its name starts with, up to the first - or
// .: option, result or exit. Option imports no other type, result may import
// option, and exit may import both. tools/layers-imports.mjs lists the forms
// of import that count, and tools/layers-paths.mjs checks the path of each.
//
// The gate gives TypeScript only the text of each file that the scan
// accepted, so TypeScript opens no file. The gate judges an import by what
// the scan found, and does not use TypeScript's search for modules. So it
// cannot see a setting in tsconfig.json that sends an import elsewhere,
// such as paths or moduleSuffixes. It cannot see code
// that is loaded in another way, such as eval or import.meta.resolve, or a
// call of require through another name, require.call, (0, require)(...),
// createRequire or import.meta.require.
// tools/gates-layers*.test.mjs hold the cases.
import { lstatSync, readdirSync, readFileSync } from "node:fs";
import { join, sep } from "node:path";
import ts from "typescript";
import { resultOf, runAsCommand } from "./gate.mjs";
import { importsIn } from "./layers-imports.mjs";
import { targetOf } from "./layers-paths.mjs";

const layers = ["generic", "data", "program", "run"];
const dataTypes = ["option", "result", "exit"];
const config = "tsconfig.json";

/** A failure: its file, the line or undefined, and the line that it prints. */
const failureAt = (path, line, words) => ({
  path,
  line,
  text: line === undefined ? `${path}: ${words}` : `${path}:${line}: ${words}`,
});
const compareText = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
/** By file, then the failures without a line, then by line, then by text. */
const byPlace = (a, b) =>
  compareText(a.path, b.path)
  || (a.line ?? 0) - (b.line ?? 0)
  || compareText(a.text, b.text);

/** An entry that the scan refuses: its key, and a failure for it. */
const misplaced = (folder, key, words) => ({
  files: [],
  refused: [key],
  failures: [failureAt(join(folder, key), undefined, words)],
});
const entriesOf = folder => readdirSync(folder, { withFileTypes: true });
const goodName = /^[A-Za-z0-9._-]+$/;
/** The files of one layer, and a failure for each entry that is not one. */
const scanLayer = (folder, layer) =>
  entriesOf(join(folder, layer)).map(entry => {
    const key = `${layer}/${entry.name}`;
    const refuse = words => misplaced(folder, key, words);
    if (entry.isSymbolicLink()) return refuse("a symbolic link");
    if (entry.isDirectory()) return refuse("a folder inside a layer");
    if (!entry.isFile() || !entry.name.endsWith(".ts"))
      return refuse("not a .ts file");
    if (!goodName.test(entry.name))
      return refuse("the name has a sign that is not allowed");
    const file = { path: join(folder, key), key, layer, entry };
    return { files: [file], refused: [], failures: [] };
  });
/**
 * The files of all the layers, the keys of the entries that the scan
 * refuses, and a failure for each of these.
 */
const scan = folder => {
  const only = `only ${layers.join(", ")} and ${config} go here`;
  const parts = entriesOf(folder).flatMap(entry => {
    const refuse = words => [misplaced(folder, entry.name, words)];
    if (entry.isSymbolicLink()) return refuse("a symbolic link");
    if (entry.isDirectory() && layers.includes(entry.name))
      return scanLayer(folder, entry.name);
    if (entry.isFile() && entry.name === config) return [];
    return refuse(only);
  });
  return {
    files: parts.flatMap(({ files }) => files),
    refused: new Set(parts.flatMap(({ refused }) => refused)),
    failures: parts.flatMap(({ failures }) => failures),
  };
};

const dataTypeOf = file =>
  file.layer === "data" ? file.entry.name.split(/[-.]/)[0] : undefined;
const layerRule = (from, to) =>
  layers.indexOf(to.layer) <= layers.indexOf(from.layer)
    ? []
    : [`the layer ${from.layer} may not import ${to.layer}`];
const typeRule = (from, to) => {
  const [mine, theirs] = [from, to].map(dataTypeOf);
  const [rank, otherRank] = [mine, theirs].map(t => dataTypes.indexOf(t));
  return rank < 0 || otherRank <= rank
    ? []
    : [`the type ${mine} may not import ${theirs}`];
};
const nameWords = `the name starts with none of ${dataTypes.join(", ")}`;
const nameRule = file => {
  const type = dataTypeOf(file);
  return type === undefined || dataTypes.includes(type)
    ? []
    : [failureAt(file.path, undefined, nameWords)];
};

/**
 * The tree of the text, or undefined if TypeScript cannot parse it. TypeScript
 * gets the text under a fixed name and no path, so it opens no file.
 */
const treeOf = text => {
  const fileName = "file.ts";
  const { diagnostics } = ts.transpileModule(text, {
    fileName,
    reportDiagnostics: true,
  });
  return diagnostics.length > 0
    ? undefined
    : ts.createSourceFile(fileName, text, ts.ScriptTarget.Latest, true);
};
/** The good imports of a file as edges, and a failure for each bad one. */
const readFile = (folder, scanned) => from => {
  const source = treeOf(readFileSync(from.path, "utf8"));
  if (source === undefined)
    return {
      edges: [],
      failures: [failureAt(from.path, undefined, "TypeScript cannot parse")],
    };
  const found = importsIn(source).map(imported => ({
    line: imported.line,
    ...targetOf(folder, from, scanned)(imported),
  }));
  const fileOf = key => scanned.known.get(key);
  const edges = found.flatMap(({ key }) =>
    key === undefined ? [] : [fileOf(key)],
  );
  const failures = found.flatMap(({ line, key, words }) => {
    const at = rule => failureAt(from.path, line, rule);
    if (words !== undefined) return [at(words)];
    if (key === undefined) return [];
    const to = fileOf(key);
    return [...layerRule(from, to), ...typeRule(from, to)].map(at);
  });
  return { edges, failures: [...nameRule(from), ...failures] };
};

/** The files that the start reaches through one import or more. */
const reachedFrom = (edges, start) => {
  const seen = new Set();
  const visit = file => {
    for (const next of edges.get(file))
      if (!seen.has(next)) {
        seen.add(next);
        visit(next);
      }
  };
  visit(start);
  return seen;
};
/** A failure for each set of files that all reach each other. */
const cyclesOf = (files, edges) => {
  const reach = new Map(files.map(file => [file, reachedFrom(edges, file)]));
  const meet = (a, b) => reach.get(a).has(b) && reach.get(b).has(a);
  const cycles = files
    .filter(file => reach.get(file).has(file))
    .map(file =>
      files
        .filter(other => meet(file, other))
        .map(({ path }) => path)
        .sort(compareText),
    );
  const byFirst = new Map(cycles.map(paths => [paths[0], paths]));
  return [...byFirst.values()].map(paths => ({
    path: paths[0],
    line: undefined,
    text: `${paths.join(", ")}: a cycle of imports`,
  }));
};

/** The entry at the path, or undefined where no entry can be. */
const entryAt = path => {
  try {
    return lstatSync(path);
  } catch (error) {
    if (error.code === "ENOENT" || error.code === "ENOTDIR") return undefined;
    throw error;
  }
};
/** The path without a slash at its end, unless it is only a slash. */
const withoutSlash = path =>
  path.length > 1 && path.endsWith(sep)
    ? withoutSlash(path.slice(0, -1))
    : path;
const folderProblem = folder => {
  const stat = entryAt(folder);
  if (stat?.isSymbolicLink()) return "a symbolic link";
  return stat?.isDirectory() ? undefined : "not a folder";
};
const failuresIn = folder => {
  const { files, refused, failures } = scan(folder);
  const known = new Map(files.map(file => [file.key, file]));
  const read = files.map(readFile(folder, { known, refused }));
  const edges = new Map(files.map((file, i) => [file, read[i].edges]));
  const empty =
    files.length === 0
      ? [failureAt(folder, undefined, "no .ts file in a layer")]
      : [];
  const all = [
    ...empty,
    ...failures,
    ...read.flatMap(({ failures }) => failures),
    ...cyclesOf(files, edges),
  ];
  return { count: files.length, failures: all.sort(byPlace) };
};

/** The exit code and output of the gate on the one folder. */
export const checkLayers = folders => {
  const gate = "layers";
  if (folders.length !== 1)
    return resultOf(gate, ["name exactly one folder"], "");
  const folder = withoutSlash(join(folders[0]));
  const problem = folderProblem(folder);
  if (problem !== undefined)
    return resultOf(gate, [`${folder}: ${problem}`], "");
  const { count, failures } = failuresIn(folder);
  return resultOf(
    gate,
    failures.map(({ text }) => text),
    `${count} files checked`,
  );
};

if (import.meta.main) runAsCommand(checkLayers);
