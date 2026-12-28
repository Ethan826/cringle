// Runs tools/tags.mjs and tools/tsdoc.mjs on small folders written for each
// case, and compares the exit code and the message. Each gate must reject what
// it claims to reject and accept a clean folder, or a green check means
// nothing. It also checks the width of each line in src, test and tools.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import {
  mkdirSync,
  mkdtempSync,
  readFileSync,
  readdirSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("..", import.meta.url));
const scratch = mkdtempSync(join(tmpdir(), "cringle-gates-"));
after(() => rmSync(scratch, { recursive: true, force: true }));

let folderCount = 0;
/** Writes the files into a new folder and returns its path. */
const folderWith = files => {
  folderCount += 1;
  const folder = join(scratch, `case-${folderCount}`);
  mkdirSync(folder);
  for (const [name, text] of Object.entries(files))
    writeFileSync(join(folder, name), text);
  return folder;
};
const emptyFolder = () => folderWith({});
const missingFolder = () => join(scratch, "missing");
/** A folder that holds only a folder named like a source file. */
const folderOfFolder = () => {
  const folder = emptyFolder();
  const inner = join(folder, "generated.ts");
  mkdirSync(inner);
  writeFileSync(join(inner, "README.md"), "Not a source file.\n");
  return folder;
};

/** Runs a gate as the check does, and returns its exit code and output. */
const run = (gate, folders) => {
  const script = join(root, "tools", `${gate}.mjs`);
  const result = spawnSync(process.execPath, [script, ...folders], {
    cwd: root,
    encoding: "utf8",
  });
  return {
    status: result.status,
    stdout: result.stdout,
    stderr: result.stderr,
  };
};
const failure = (gate, lines) => ({
  status: 1,
  stdout: "",
  stderr: lines.map(line => `${gate}: FAIL: ${line}\n`).join(""),
});
const success = (gate, line) => ({
  status: 0,
  stdout: `${gate}: ${line}\n`,
  stderr: "",
});

// The tag gate.

const owner = [
  "export type Tagged =",
  '  | { readonly _tag: "A"; readonly value: number }',
  '  | { readonly _tag: "B"; readonly value: number };',
  'export const isA = (x: Tagged) => x._tag === "A";',
  "",
].join("\n");
/** A line for each way to touch the tag of `Tagged`, which `owner` owns. */
const foreignUses = {
  property: "export const read = (x: Tagged) => x._tag;",
  element: 'export const read = (x: Tagged) => x["_tag"];',
  destructured: "export const read = ({ _tag }: Tagged) => _tag;",
  renamed: "export const read = ({ _tag: tag }: Tagged) => tag;",
  in: 'export const read = (x: Tagged) => "_tag" in x;',
  written: 'export const made: Tagged = { _tag: "A", value: 1 };',
};
const importLine = 'import { isA, type Tagged } from "./owner.ts";';
/** A type of the user's file, with a use of its own tag on each line. */
const ownLines = [
  'type Mine = { readonly _tag: "M" };',
  'export const mine: Mine = { _tag: "M" };',
  "export const mineTag = mine._tag;",
];
const cleanUser = [
  importLine,
  "// A comment that names x._tag is no use of it.",
  'export const check = (x: Tagged) => isA(x) ? "A" : "B";',
  "",
].join("\n");
const goodTags = () => folderWith({ "owner.ts": owner, "user.ts": cleanUser });
/** A folder whose user file has `use` on line 2 after its own lines. */
const badTags = (use, own = []) =>
  folderWith({
    "owner.ts": owner,
    "user.ts": [importLine, use, ...own, ""].join("\n"),
  });
const leakAt = (folder, line) =>
  `${join(folder, "user.ts")}:${line}: use a constructor or predicate`;

test("tags: a clean folder passes", () => {
  assert.deepEqual(
    run("tags", [goodTags()]),
    success("tags", "2 files checked"),
  );
});

for (const [form, use] of Object.entries(foreignUses)) {
  test(`tags: rejects another file's tag, ${form}`, () => {
    const folder = badTags(use);
    assert.deepEqual(
      run("tags", [folder]),
      failure("tags", [leakAt(folder, 2)]),
    );
  });
  test(`tags: rejects it in a file with its own tag, ${form}`, () => {
    const folder = badTags(use, ownLines);
    assert.deepEqual(
      run("tags", [folder]),
      failure("tags", [leakAt(folder, 2)]),
    );
  });
}

test("tags: a file may use its own tag", () => {
  const user = [importLine, ...ownLines, ""].join("\n");
  const folder = folderWith({ "owner.ts": owner, "user.ts": user });
  assert.deepEqual(run("tags", [folder]), success("tags", "2 files checked"));
});

/**
 * A case with two uses on its line, a destructured name and an object written
 * with the tag, so the gate reports the line twice.
 */
const twoUses = [
  "export const a =",
  '({ _tag }: Tagged = { ["_tag"]: "A", value: 1 }) => _tag;',
];
/**
 * More cases, each one line of a file that imports `Tagged` and declares its
 * own tagged type `Mine`. A case written as several parts is joined with
 * spaces into one line.
 */
const mustFail = [
  'export const a = (x: Tagged | { missing: true }) => "_tag" in x;',
  'export const a = (_tag: "A"): Tagged => ({ _tag, value: 1 });',
  "export const a = <T extends Tagged>(x: T) => x._tag;",
  'export const a = <T extends Tagged>(x: T) => "_tag" in x;',
  "export const a = (x: Tagged | undefined) => x?._tag;",
  'export const a = (x?: Tagged) => x?.["_tag"];',
  "export const a = (x: Tagged) => { let t; ({ _tag: t } = x); return t; };",
  [
    "export const a = (x: Tagged) =>",
    "{ let _tag; ({ _tag } = x); return _tag; };",
  ],
  'export const a: Tagged = { "_tag": "A", value: 1 };',
  ["export const a: Tagged | { missing: true } =", '{ _tag: "A", value: 1 };'],
  "export const a = (x: Tagged) => x[`_tag`];",
  'export const a: Tagged = { ["_tag"]: "A", value: 1 };',
  "export const a = <T extends Tagged | null>(x: T) => x?._tag;",
  [
    "export const a = <T extends Tagged | { missing: true }>(x: T) =>",
    '"_tag" in x;',
  ],
  twoUses,
  "export const a = (x: Mine | Tagged) => x._tag;",
  [
    "export const a = (x: { t: Tagged }) =>",
    "{ let t; ({ t: { _tag: t } } = x); return t; };",
  ],
  "export const a = (x: Tagged[]) => { let t; [{ _tag: t }] = x; return t; };",
  [
    "export const a = (x: Tagged[]) =>",
    "{ let t; for ({ _tag: t } of x) ; return t; };",
  ],
  "export const a = (x: Mine) => { let t; ({ _tag: t } = x); return t; };",
  'export const a = (x: Tagged) => x[("_tag")];',
  'export const a = (x: Tagged) => ("_tag") in x;',
  'export const a = (x: Tagged) => x["_tag" as const];',
  'const key = "_tag"; export const a = (x: Tagged) => x[key];',
  'const key = "_tag"; export const a = ({ [key]: t }: Tagged) => t;',
];
const mustPass = [
  'const _tag = "value"; export const a = (x: Tagged) => x[_tag];',
  'const _tag = "value"; export const a = (x: Tagged) => _tag in x;',
  'export const a = (x: Mine) => "_tag" in x;',
  'export const a = (x: Mine | { missing: true }) => "_tag" in x;',
  [
    'export const a: Mine[] = [{ _tag: "M" }];',
    'export const b = { inner: { _tag: "M" } as const };',
  ],
  "const [_tag] = [1]; export const y = _tag;",
  "const { ..._tag } = { value: 1 }; export const y = _tag;",
];
const caseName = index => `case-${String(index).padStart(2, "0")}.ts`;
/** A folder with the owner and one file for each case, the case on line 3. */
const caseFolder = cases =>
  folderWith({
    "owner.ts": owner,
    ...Object.fromEntries(
      cases.map((parts, index) => [
        caseName(index),
        [importLine, ownLines[0], [parts].flat().join(" "), ""].join("\n"),
      ]),
    ),
  });
/** The lines of a message, sorted, since files may be read in any order. */
const sortedLines = text => text.split("\n").filter(Boolean).sort();

test("tags: rejects each further case on its line, once for each use", () => {
  const folder = caseFolder(mustFail);
  const result = run("tags", [folder]);
  const expected = mustFail.flatMap((parts, index) =>
    Array.from(
      { length: parts === twoUses ? 2 : 1 },
      () =>
        `tags: FAIL: ${join(folder, caseName(index))}:3: `
        + "use a constructor or predicate",
    ),
  );
  assert.deepEqual(
    { ...result, stderr: sortedLines(result.stderr) },
    { status: 1, stdout: "", stderr: expected.sort() },
  );
});

test("tags: accepts each further case that is no use of another tag", () => {
  const files = mustPass.length + 1;
  assert.deepEqual(
    run("tags", [caseFolder(mustPass)]),
    success("tags", `${files} files checked`),
  );
});

test("tags: names a bad file in the first folder and in the second", () => {
  const good = goodTags();
  const bad = badTags(foreignUses.property);
  const expected = failure("tags", [leakAt(bad, 2)]);
  assert.deepEqual(run("tags", [bad, good]), expected);
  assert.deepEqual(run("tags", [good, bad]), expected);
});

test("tags: rejects another file's tag in a .types.ts file", () => {
  const folder = folderWith({
    "owner.ts": owner,
    "reader.types.ts": [importLine, foreignUses.property, ""].join("\n"),
  });
  const at = `${join(folder, "reader.types.ts")}:2`;
  assert.deepEqual(
    run("tags", [folder]),
    failure("tags", [`${at}: use a constructor or predicate`]),
  );
});

/** The folders that the check gives to the tag gate. */
const taggedFolders = ["src", "sketch/tracked"];
/** Every TypeScript file in a folder of the repository and below it. */
const sourcesIn = folder =>
  readdirSync(join(root, folder), { recursive: true, withFileTypes: true })
    .filter(entry => entry.isFile() && entry.name.endsWith(".ts"))
    .map(entry => entry.name);

test("tags: the run on src and the sketch counts every .types.ts file", () => {
  const counts = taggedFolders.map(folder => ({
    all: sourcesIn(folder).length,
    types: sourcesIn(folder).filter(name => name.endsWith(".types.ts")).length,
  }));
  // The count must include files that end in .types.ts, so the sketch needs
  // some, or the check below would say nothing about them.
  assert.ok(counts.every(({ all }) => all > 0));
  assert.ok(counts.some(({ types }) => types > 0));
  const total = counts.reduce((sum, { all }) => sum + all, 0);
  assert.deepEqual(
    run("tags", taggedFolders),
    success("tags", `${total} files checked`),
  );
});

/**
 * Names called _tag that take nothing out of an object. Each runs in a file
 * without a tagged type, where any use of a tag would fail.
 */
const harmlessNames = {
  "the first element of an array": "const [_tag] = [1]; export const y = _tag;",
  "the rest of an object":
    "const { ..._tag } = { value: 1 }; export const y = _tag;",
};

for (const [form, line] of Object.entries(harmlessNames))
  test(`tags: a _tag that is ${form} passes without a tagged type`, () => {
    const folder = folderWith({ "plain.ts": `${line}\n` });
    assert.deepEqual(run("tags", [folder]), success("tags", "1 files checked"));
  });

// The TSDoc gate.

const documented = [
  "/** A number. */",
  "export const one = (): number => 1;",
  "/** A count. */",
  "export type Count = number;",
  "/** A private name. */",
  "type Name = string;",
  "/** With no argument. */",
  "export function pick(): Name;",
  "/** With a name. */",
  "export function pick(name: Name): Name;",
  'export function pick(name: Name = "") {',
  "  return name;",
  "}",
  "/** Twice a number. */",
  "export function twice(n: number) {",
  "  return 2 * n;",
  "}",
  "",
].join("\n");
const goodDocs = () => folderWith({ "clean.ts": documented });

/** The documented file with the comment on line `line` replaced. */
const withComment = (line, comment) =>
  documented
    .split("\n")
    .map((text, index) => (index === line - 1 ? comment : text))
    .join("\n");
const declarations = {
  "an exported arrow function": 1,
  "an exported type": 3,
  "a private type": 5,
  "one overload of several": 9,
  "an exported function without overloads": 14,
};
const badComments = { missing: "", empty: "/** */", blank: "/**\n *\n */" };

test("tsdoc: a clean file passes", () => {
  assert.deepEqual(
    run("tsdoc", [goodDocs()]),
    success("tsdoc", "6 declarations checked"),
  );
});

for (const [place, line] of Object.entries(declarations))
  for (const [kind, comment] of Object.entries(badComments))
    test(`tsdoc: rejects a ${kind} comment on ${place}`, () => {
      const folder = folderWith({ "bad.ts": withComment(line, comment) });
      const shift = comment.split("\n").length - 1;
      const at = `${join(folder, "bad.ts")}:${line + 1 + shift}`;
      assert.deepEqual(
        run("tsdoc", [folder]),
        failure("tsdoc", [`${at}: write a TSDoc comment`]),
      );
    });

/** Ways to export `f` that name it apart from its declaration. */
const exportLists = [
  "export { f };",
  "export { f as g };",
  "export default f;",
];
/** A file that declares `f` on line 2, under `comment`, and exports it. */
const listedExport = (comment, line) =>
  [comment, "const f = (): number => 1;", line, ""].join("\n");

for (const line of exportLists) {
  test(`tsdoc: rejects an undocumented f behind ${line}`, () => {
    const folder = folderWith({ "bad.ts": listedExport("", line) });
    const at = `${join(folder, "bad.ts")}:2`;
    assert.deepEqual(
      run("tsdoc", [folder]),
      failure("tsdoc", [`${at}: write a TSDoc comment`]),
    );
  });
  test(`tsdoc: accepts a documented f behind ${line}`, () => {
    const text = listedExport("/** One. */", line);
    assert.deepEqual(
      run("tsdoc", [folderWith({ "good.ts": text })]),
      success("tsdoc", "1 declarations checked"),
    );
  });
}

test("tsdoc: rejects an undocumented export default of an expression", () => {
  const folder = folderWith({ "bad.ts": "export default () => 1;\n" });
  const at = `${join(folder, "bad.ts")}:1`;
  assert.deepEqual(
    run("tsdoc", [folder]),
    failure("tsdoc", [`${at}: write a TSDoc comment`]),
  );
});

test("tsdoc: accepts a documented export default of an expression", () => {
  const text = "/** One. */\nexport default () => 1;\n";
  assert.deepEqual(
    run("tsdoc", [folderWith({ "good.ts": text })]),
    success("tsdoc", "1 declarations checked"),
  );
});

test("tsdoc: accepts a private const without a comment", () => {
  const text = "/** One. */\nexport const one = 1;\nconst two = 2;\n";
  assert.deepEqual(
    run("tsdoc", [folderWith({ "good.ts": text })]),
    success("tsdoc", "1 declarations checked"),
  );
});

/** A file that takes `f` out of a nested value on line 2 and exports it. */
const nestedExport = comment =>
  [comment, "const { a: [, f] } = { a: [0, 1] };", "export { f };", ""].join(
    "\n",
  );

test("tsdoc: rejects an undocumented f taken out of a nested value", () => {
  const folder = folderWith({ "bad.ts": nestedExport("") });
  const at = `${join(folder, "bad.ts")}:2`;
  assert.deepEqual(
    run("tsdoc", [folder]),
    failure("tsdoc", [`${at}: write a TSDoc comment`]),
  );
});

test("tsdoc: accepts a documented f taken out of a nested value", () => {
  assert.deepEqual(
    run("tsdoc", [folderWith({ "good.ts": nestedExport("/** One. */") })]),
    success("tsdoc", "1 declarations checked"),
  );
});

/** Types that a function may declare inside its body. */
const innerTypes = {
  "a type alias": "  type Doubled = number;",
  "an interface": "  interface Doubled { readonly n: number }",
};
/** A documented function with `type` on line 4, under `comment` on line 3. */
const withInnerType = (comment, type) =>
  [
    "/** Twice a number. */",
    "export function twice(n: number) {",
    comment,
    type,
    "  return 2 * n;",
    "}",
    "",
  ].join("\n");

for (const [kind, type] of Object.entries(innerTypes)) {
  test(`tsdoc: rejects an undocumented ${kind} inside a function`, () => {
    const folder = folderWith({ "bad.ts": withInnerType("", type) });
    const at = `${join(folder, "bad.ts")}:4`;
    assert.deepEqual(
      run("tsdoc", [folder]),
      failure("tsdoc", [`${at}: write a TSDoc comment`]),
    );
  });
  test(`tsdoc: accepts a documented ${kind} inside a function`, () => {
    const text = withInnerType("  /** A number twice as large. */", type);
    assert.deepEqual(
      run("tsdoc", [folderWith({ "good.ts": text })]),
      success("tsdoc", "2 declarations checked"),
    );
  });
}

// Line width. The formatter does not wrap a comment or a string, so a line
// can pass `bun run format:check` and still be too wide.

const widthLimit = 80;
const widthFolders = ["src", "test", "tools"];
const isCode = name => name.endsWith(".ts") || name.endsWith(".mjs");

test(`every line of the code fits in ${widthLimit} columns`, () => {
  const files = widthFolders.flatMap(folder =>
    readdirSync(join(root, folder), { recursive: true })
      .filter(isCode)
      .map(name => join(folder, name)),
  );
  assert.notDeepEqual(files, []);
  const wide = files.flatMap(file =>
    readFileSync(join(root, file), "utf8")
      .split("\n")
      .flatMap((line, index) =>
        line.length > widthLimit ? [`${file}:${index + 1}`] : [],
      ),
  );
  assert.deepEqual(wide, []);
});

// Both gates.

const goodFolders = { tags: goodTags, tsdoc: goodDocs };
for (const [gate, good] of Object.entries(goodFolders)) {
  test(`${gate}: fails when no folder is named`, () => {
    assert.deepEqual(
      run(gate, []),
      failure(gate, ["name at least one folder"]),
    );
  });
  test(`${gate}: fails for an empty folder beside a good one`, () => {
    const empty = emptyFolder();
    const expected = failure(gate, [`${empty} has no files to check`]);
    assert.deepEqual(run(gate, [empty]), expected);
    assert.deepEqual(run(gate, [good(), empty]), expected);
  });
  test(`${gate}: fails for a folder whose only .ts is a folder`, () => {
    const folder = folderOfFolder();
    const expected = failure(gate, [`${folder} has no files to check`]);
    assert.deepEqual(run(gate, [folder]), expected);
    assert.deepEqual(run(gate, [good(), folder]), expected);
  });
  test(`${gate}: fails for a missing folder beside a good one`, () => {
    const missing = missingFolder();
    const expected = failure(gate, [`${missing} is not a folder`]);
    assert.deepEqual(run(gate, [missing]), expected);
    assert.deepEqual(run(gate, [good(), missing]), expected);
  });
}
