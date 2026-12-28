// Runs the TSDoc gate on small folders written for each case, and compares
// the exit code and the message.
import assert from "node:assert/strict";
import { join } from "node:path";
import { test } from "node:test";
import {
  call,
  documented,
  failure,
  run,
  scratchFolders,
  success,
} from "./gates-helpers.mjs";

const { folderWith, goodDocs } = scratchFolders();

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
        call("tsdoc", [folder]),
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
      call("tsdoc", [folder]),
      failure("tsdoc", [`${at}: write a TSDoc comment`]),
    );
  });
  test(`tsdoc: accepts a documented f behind ${line}`, () => {
    const text = listedExport("/** One. */", line);
    assert.deepEqual(
      call("tsdoc", [folderWith({ "good.ts": text })]),
      success("tsdoc", "1 declarations checked"),
    );
  });
}

test("tsdoc: rejects an undocumented export default of an expression", () => {
  const folder = folderWith({ "bad.ts": "export default () => 1;\n" });
  const at = `${join(folder, "bad.ts")}:1`;
  assert.deepEqual(
    call("tsdoc", [folder]),
    failure("tsdoc", [`${at}: write a TSDoc comment`]),
  );
});

test("tsdoc: accepts a documented export default of an expression", () => {
  const text = "/** One. */\nexport default () => 1;\n";
  assert.deepEqual(
    call("tsdoc", [folderWith({ "good.ts": text })]),
    success("tsdoc", "1 declarations checked"),
  );
});

test("tsdoc: accepts a private const without a comment", () => {
  const text = "/** One. */\nexport const one = 1;\nconst two = 2;\n";
  assert.deepEqual(
    call("tsdoc", [folderWith({ "good.ts": text })]),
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
    call("tsdoc", [folder]),
    failure("tsdoc", [`${at}: write a TSDoc comment`]),
  );
});

test("tsdoc: accepts a documented f taken out of a nested value", () => {
  assert.deepEqual(
    call("tsdoc", [folderWith({ "good.ts": nestedExport("/** One. */") })]),
    success("tsdoc", "1 declarations checked"),
  );
});

test("tsdoc: reads every file of a folder", () => {
  const text = "export const one = 1;\n";
  const folder = folderWith({ "a.ts": text, "b.ts": text });
  const messages = ["a.ts", "b.ts"].map(
    name => `${join(folder, name)}:1: write a TSDoc comment`,
  );
  const result = call("tsdoc", [folder]);
  assert.deepEqual(
    { ...result, stderr: result.stderr.split("\n").sort() },
    {
      ...failure("tsdoc", []),
      stderr: failure("tsdoc", messages).stderr.split("\n").sort(),
    },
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
      call("tsdoc", [folder]),
      failure("tsdoc", [`${at}: write a TSDoc comment`]),
    );
  });
  test(`tsdoc: accepts a documented ${kind} inside a function`, () => {
    const text = withInnerType("  /** A number twice as large. */", type);
    assert.deepEqual(
      call("tsdoc", [folderWith({ "good.ts": text })]),
      success("tsdoc", "2 declarations checked"),
    );
  });
}
