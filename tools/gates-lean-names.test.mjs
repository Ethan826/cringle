// Axioms.lean imports every proof about the draft model, and Lean refuses two
// files with one name. A draft that imports only a few files cannot show that.
// This reads the text of the files, so it misses names that Lean generates.
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { root } from "./gates-helpers.mjs";

const model = join(root, "research/laws/tracked");
const kinds = "def|theorem|abbrev|structure|inductive|class";
const declaration = new RegExp(
  String.raw`^(?:@\[[^\]]*\] )?(?:protected |noncomputable )*`
    + String.raw`(?:${kinds}) ([^\s({:[]+)`,
);

/** The full name of each declaration in a Lean text, in order. */
const namesIn = text => {
  const open = [];
  return text.split("\n").flatMap(line => {
    const [, opened] = /^namespace (\S+)/.exec(line) ?? [];
    if (opened) open.push(opened);
    if (/^section(?: \S+)?$/.test(line)) open.push("");
    // A comment may also have a line that begins with "end".
    if (/^end(?: \S+)?$/.test(line)) open.pop();
    const [, name] = declaration.exec(line) ?? [];
    if (!name) return [];
    if (name.startsWith("_root_.")) return [name.slice("_root_.".length)];
    return [[...open, name].filter(part => part !== "").join(".")];
  });
};
/** Each name that two files declare, with both files. */
const clashes = files => {
  const owners = new Map();
  return files.flatMap(([file, text]) =>
    namesIn(text).flatMap(name => {
      const owner = owners.get(name);
      owners.set(name, owner ?? file);
      return owner && owner !== file ? [`${name}: ${owner} and ${file}`] : [];
    }),
  );
};

test("lean names: a name in two files is found, also in another form", () => {
  const first = "namespace A\nnamespace B\ndef c : Nat := 0\nend B\nend A\n";
  const same =
    "namespace A\n/-- The\nend. -/\ntheorem B.c : True := trivial\nend A\n";
  const other = "namespace A\nstructure c where\nend A\n";
  assert.deepEqual(
    clashes([
      ["1", first],
      ["2", same],
    ]),
    ["A.B.c: 1 and 2"],
  );
  assert.deepEqual(
    clashes([
      ["1", first],
      ["3", other],
    ]),
    [],
  );
});
test("lean names: no two files of the model declare one name", () => {
  const files = readdirSync(model)
    .filter(name => name.endsWith(".lean"))
    .map(name => [name, readFileSync(join(model, name), "utf8")]);
  const names = files.flatMap(([, text]) => namesIn(text));
  assert.ok(names.length > 1000, `only ${names.length} names`);
  assert.deepEqual(clashes(files), []);
});
