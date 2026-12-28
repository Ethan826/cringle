// Further cases for the tag gate, each one line of a file: uses of another
// file's tag that it must reject, and names that are no use of a tag.
import assert from "node:assert/strict";
import { join } from "node:path";
import { test } from "node:test";
import {
  call,
  importLine,
  owner,
  ownLines,
  run,
  scratchFolders,
  success,
} from "./gates-helpers.mjs";

const { folderWith } = scratchFolders();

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
    call("tags", [caseFolder(mustPass)]),
    success("tags", `${files} files checked`),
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
    assert.deepEqual(
      call("tags", [folder]),
      success("tags", "1 files checked"),
    );
  });
