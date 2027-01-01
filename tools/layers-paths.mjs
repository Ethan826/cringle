// The path of one import, as tools/layers.mjs checks it. The checks run in
// this order, and only the first problem counts: the path is not a plain
// string, it names a package, it does not end in .ts, it leads out of the
// folder, it is not the shortest path from the importing file, or no file that
// the scan accepted has exactly that path, capital letters included. An import
// of an entry that the scan refused, or of a path below one, gives no line
// here, whether or not something is there. So this module does not read the
// disk, and follows no link. It does not use TypeScript's search for modules.
import { dirname, isAbsolute, relative, resolve, sep } from "node:path";

/** The path from the folder of one file to another, in its shortest form. */
const shortestPath = (from, to) => {
  const path = relative(dirname(from), to).split(sep).join("/");
  return path.startsWith("../") ? path : `./${path}`;
};
/** A reference path may leave out the ./ at its start. */
const isShortest = (kind, path, shortest) =>
  path === shortest || (kind === "reference" && `./${path}` === shortest);
/** Whether the key names a refused entry or a path below one. */
const isBelowRefused = (refused, key) =>
  key
    .split("/")
    .some((_, index, parts) =>
      refused.has(parts.slice(0, index + 1).join("/")),
    );
const isRelative = path => path.startsWith("./") || path.startsWith("../");
const isOutside = inside =>
  inside === ""
  || inside === ".."
  || inside.startsWith(`..${sep}`)
  || isAbsolute(inside);

/**
 * The file that an import leads to, as its key, or the first problem with
 * its path. Neither, for a path at or below an entry that the scan refused.
 * The scan has the known files by key, such as data/option.ts, and the keys
 * of the refused entries.
 */
export const targetOf = (folder, from, scanned) => imported => {
  const { kind, path } = imported;
  if (path === undefined) return { words: "the path is not a plain string" };
  if (kind === "types" || (kind === "module" && !isRelative(path)))
    return { words: "imports a package" };
  if (!path.endsWith(".ts")) return { words: "the path does not end in .ts" };
  const target = resolve(dirname(from.path), path);
  const inside = relative(resolve(folder), target);
  if (isOutside(inside)) return { words: "the path leads out of the folder" };
  if (!isShortest(kind, path, shortestPath(from.path, target)))
    return { words: "the path is not in its shortest form" };
  const key = inside.split(sep).join("/");
  if (scanned.known.has(key)) return { key };
  return isBelowRefused(scanned.refused, key)
    ? {}
    : { words: "no file has exactly this path" };
};
