// Runs the layers gate on small folders written for each case: the pairs of
// layers, the forms of import, the cycles and the pairs of data types.
// gates-layers-input.test.mjs holds the cases about files and paths.
import assert from "node:assert/strict";
import { join } from "node:path";
import { test } from "node:test";
import { call, failure, scratchFolders, success } from "./gates-helpers.mjs";

const { folderWith } = scratchFolders();

/** What each layer may import, as the table of decision 125 says. */
const mayImport = {
  generic: ["generic"],
  data: ["generic", "data"],
  program: ["generic", "data", "program"],
  run: ["generic", "data", "program", "run"],
};
/** A name that the rule about data types allows in any layer. */
const nameIn = (layer, base) =>
  layer === "data" ? `option-${base}.ts` : `${base}.ts`;

for (const [from, allowed] of Object.entries(mayImport))
  for (const to of Object.keys(mayImport))
    test(`layers: ${from} importing ${to}`, () => {
      const [a, b] = [nameIn(from, "a"), nameIn(to, "b")];
      const path = from === to ? `./${b}` : `../${to}/${b}`;
      const folder = folderWith({
        [`${from}/${a}`]: `import "${path}";\n`,
        [`${to}/${b}`]: "export const b = 1;\n",
      });
      const at = `${join(folder, from, a)}:1`;
      assert.deepEqual(
        call("layers", [folder]),
        allowed.includes(to)
          ? success("layers", "2 files checked")
          : failure("layers", [
              `${at}: the layer ${from} may not import ${to}`,
            ]),
      );
    });

const step = "../program/step.ts";
/** Each form of import, in data/option.ts, and the line where it starts. */
const forms = {
  import: [`import { x } from "${step}";`],
  "import type": [`import type { X } from "${step}";`],
  effect: [`import "${step}";`],
  backquotes: [`export const s = require(\`${step}\`);`],
  "export from": [`export { x } from "${step}";`],
  "export star": [`export * from "${step}";`],
  "import() as a value": [`export const load = () => import("${step}");`],
  "import() as a type": [`export type S = typeof import("${step}");`],
  "import() as a type name": [`export type S = import("${step}").X;`],
  "import = require": [`import step = require("${step}");`],
  require: [`export const s = require("${step}");`],
  "require that the file defines": [
    "const require = (path: string) => path;",
    `export const s = require("${step}");`,
  ],
  "declare module": [`declare module "${step}" {}`],
  "reference path": [`/// <reference path="${step}" />`],
};
const stepFile = "export const x = 1;\nexport type X = number;\n";

for (const [form, lines] of Object.entries(forms))
  test(`layers: counts ${form}`, () => {
    const folder = folderWith({
      "data/option.ts": [...lines, ""].join("\n"),
      "program/step.ts": stepFile,
    });
    const at = `${join(folder, "data", "option.ts")}:${lines.length}`;
    assert.deepEqual(
      call("layers", [folder]),
      failure("layers", [`${at}: the layer data may not import program`]),
    );
  });

test("layers: /// <reference types> names a package", () => {
  const folder = folderWith({
    "data/option.ts": `/// <reference types="${step}" />\n`,
    "program/step.ts": stepFile,
  });
  const at = `${join(folder, "data", "option.ts")}:1`;
  assert.deepEqual(
    call("layers", [folder]),
    failure("layers", [`${at}: imports a package`]),
  );
});

test("layers: /// <reference path> without ./ may import", () => {
  const folder = folderWith({
    "data/option.ts": '/// <reference path="option-core.ts" />\n',
    "data/option-core.ts": stepFile,
  });
  assert.deepEqual(
    call("layers", [folder]),
    success("layers", "2 files checked"),
  );
});

/** A folder of generic files, each with the imports of its list. */
const importing = graph =>
  folderWith(
    Object.fromEntries(
      Object.entries(graph).map(([name, imports]) => [
        `generic/${name}.ts`,
        [...imports.map(other => `import "./${other}.ts";`), ""].join("\n"),
      ]),
    ),
  );
/** The line for a cycle through the named files of the folder. */
const cycle = (folder, names) =>
  `${names.map(name => join(folder, "generic", `${name}.ts`)).join(", ")}`
  + ": a cycle of imports";

test("layers: a file that imports itself is a cycle", () => {
  const folder = importing({ a: ["a"] });
  assert.deepEqual(
    call("layers", [folder]),
    failure("layers", [cycle(folder, ["a"])]),
  );
});

test("layers: refuses cycles of two and of three files", () => {
  const two = importing({ a: ["b"], b: ["a"] });
  assert.deepEqual(
    call("layers", [two]),
    failure("layers", [cycle(two, ["a", "b"])]),
  );
  const three = importing({ a: ["b"], b: ["c"], c: ["a"] });
  assert.deepEqual(
    call("layers", [three]),
    failure("layers", [cycle(three, ["a", "b", "c"])]),
  );
});

test("layers: a cycle of imports only for types", () => {
  const typeOf = other => `import type { T } from "./${other}.ts";`;
  const file = other => `${typeOf(other)}\nexport type T = number;\n`;
  const two = folderWith({
    "generic/a.ts": file("b"),
    "generic/b.ts": file("a"),
  });
  assert.deepEqual(
    call("layers", [two]),
    failure("layers", [cycle(two, ["a", "b"])]),
  );
  const three = folderWith({
    "generic/a.ts": file("b"),
    "generic/b.ts": file("c"),
    "generic/c.ts": file("a"),
  });
  assert.deepEqual(
    call("layers", [three]),
    failure("layers", [cycle(three, ["a", "b", "c"])]),
  );
});

test("layers: two files may import a third", () => {
  const folder = importing({ a: ["c"], b: ["c"], c: [] });
  assert.deepEqual(
    call("layers", [folder]),
    success("layers", "3 files checked"),
  );
});

test("layers: two loops through one file give one line", () => {
  const folder = importing({ a: ["b", "c"], b: ["a"], c: ["a"] });
  assert.deepEqual(
    call("layers", [folder]),
    failure("layers", [cycle(folder, ["a", "b", "c"])]),
  );
});

test("layers: two cycles that share no file give two lines", () => {
  const folder = importing({ a: ["b"], b: ["a"], c: ["d"], d: ["c"] });
  assert.deepEqual(
    call("layers", [folder]),
    failure("layers", [cycle(folder, ["a", "b"]), cycle(folder, ["c", "d"])]),
  );
});

/** What each data type may import, as rule 4 of the layers says. */
const mayUse = {
  option: ["option"],
  result: ["option", "result"],
  exit: ["option", "result", "exit"],
};
for (const [from, allowed] of Object.entries(mayUse))
  for (const to of Object.keys(mayUse))
    test(`layers: the data type ${from} importing ${to}`, () => {
      const folder = folderWith({
        [`data/${from}-map.ts`]: `import "./${to}-core.ts";\n`,
        [`data/${to}-core.ts`]: "export const core = 1;\n",
      });
      const at = `${join(folder, "data", `${from}-map.ts`)}:1`;
      assert.deepEqual(
        call("layers", [folder]),
        allowed.includes(to)
          ? success("layers", "2 files checked")
          : failure("layers", [`${at}: the type ${from} may not import ${to}`]),
      );
    });

test("layers: a data file of another type fails, only for its name", () => {
  const folder = folderWith({
    "data/optional.ts": 'import "./exit-core.ts";\n',
    "data/exit-core.ts": "export const core = 1;\n",
  });
  const at = join(folder, "data", "optional.ts");
  assert.deepEqual(
    call("layers", [folder]),
    failure("layers", [
      `${at}: the name starts with none of option, result, exit`,
    ]),
  );
});
