// Searches for a recovery that compiles and whose type is false.
//
// It writes one small function for each error type, tag type and claim, and asks
// TypeScript which of them compile. It then runs those with every value that
// TypeScript lets in, and checks the claim. A claim says that no failure is
// left, that the callback gets a certain type, or that the failure left over has
// a certain type.
import assert from "node:assert/strict";
import {
  compile,
  conclude,
  load,
  mine,
  valueLines,
  valuesFor,
} from "./compiled.mjs";

const isObject = value =>
  (typeof value === "object" || typeof value === "function") && value !== null;
const has = (key, test) => value => isObject(value) && test(value[key]);
const is = expected => value => value === expected;
const isText = value => typeof value === "string";
const both = (left, right) => value => left(value) && right(value);
const either = (left, right) => value => left(value) || right(value);

const tagged = (tag, key, test) => both(has("_tag", is(tag)), has(key, test));
const isNumber = value => typeof value === "number";
const isA = tagged("A", "a", isNumber);
const isA2 = tagged("A", "b", isText);
const isB = has("_tag", is("B"));
const isUntagged = has("m", isText);
const isEnum = tagged("A", "e", value => typeof value === "boolean");
const isOptional = has("_tag", either(is(undefined), is("A")));
const isWide = has("_tag", isText);

/** Error types, each with a test of whether a value really has it. */
const errors = {
  A: ['{ readonly _tag: "A"; readonly a: number }', isA],
  B: ['{ readonly _tag: "B" }', isB],
  A2: ['{ readonly _tag: "A"; readonly b: string }', isA2],
  Untagged: ["{ readonly m: string }", isUntagged],
  Optional: ['{ readonly _tag?: "A" }', isOptional],
  Wide: ["{ readonly _tag: string }", isWide],
  Union: [
    '{ readonly _tag: "A" | "B" }',
    has("_tag", either(is("A"), is("B"))),
  ],
  Pattern: [
    "{ readonly _tag: `A${string}` }",
    has("_tag", tag => isText(tag) && tag.startsWith("A")),
  ],
  Enum: ["{ readonly _tag: Text.A; readonly e: boolean }", isEnum],
  Numeric: ["{ readonly _tag: Code.Read }", has("_tag", is(1))],
  Callable: [
    '(() => number) & { readonly _tag: "A" }',
    both(value => typeof value === "function", has("_tag", is("A"))),
  ],
  Text: ["string", isText],
  Unknown: ["unknown", () => true],
  Never: ["never", () => false],
};
const pairs = ["A|B", "A|A2", "A|Untagged", "A|Optional", "A|Wide", "A|Enum"];
for (const pair of [...pairs, "A|Text", "B|Pattern", "A|Callable"]) {
  const [left, right] = pair.split("|").map(name => errors[name]);
  errors[pair.replace("|", "Or")] = [
    `(${left[0]}) | (${right[0]})`,
    either(left[1], right[1]),
  ];
}
const tags = {
  A: '"A"',
  B: '"B"',
  Either: '"A" | "B"',
  Wide: "string",
  Pattern: "`A${string}`",
  Enum: "Text.A",
  Numeric: "Code.Read",
  Branded: '"A" & { readonly brand: 1 }',
};
// Written so that each tag keeps its literal type. The numbers have type number.
const errorValues = [
  '{ _tag: "A", a: 1 } as const',
  '{ _tag: "B" } as const',
  '{ _tag: "A", b: "b" } as const',
  '{ _tag: "A", m: "m" } as const',
  '{ _tag: "B", m: "m" } as const',
  '{ m: "m" } as const',
  '{ _tag: "Ab", m: "m" } as const',
  '{ _tag: "A", a: 1, b: "b", m: "m", e: true } as const',
  "{ _tag: Text.A, e: true } as const",
  "{ _tag: numbers[0] }",
  "{ _tag: numbers[1] }",
  'Object.assign(() => 1, { _tag: "A" } as const)',
  '"plain"',
];
const tagValues = ['"A"', '"B"', '"Ab"', "Text.A", "numbers[0]", "numbers[1]"];

const names = Object.keys(errors);
const claims = [
  { kind: "pure", check: "" },
  ...names.map(check => ({ kind: "callback", check })),
  ...names.map(check => ({ kind: "left", check })),
];
const recoveries = {
  catchTag: "catchTag(tag, next)",
  catch: "Recover.catch(next)",
};
const typeOfResult = ({ kind, check }) => {
  if (kind === "pure") return "Program<unknown, never>";
  return kind === "left"
    ? `Program<unknown, Failure<E_${check}>>`
    : "Program<unknown, unknown>";
};
const cases = [];
for (const error of mine(names))
  for (const claim of claims)
    for (const [recovery, call] of Object.entries(recoveries))
      for (const tag of recovery === "catch" ? ["A"] : Object.keys(tags))
        cases.push({ error, tag, recovery, call, ...claim });

/** The start of the generated file, with imports from where root points. */
const headerFor = root => `
import { fail, type Failure } from "${root("../do/result.ts")}";
import { pipe } from "${root("../do/pipe.ts")}";
import { succeed, type Program } from "${root("program.ts")}";
import * as Recover from "${root("recover.ts")}";
import { catchTag } from "${root("recover.ts")}";
enum Text { A = "A" }
enum Code { Read = 1, Write = 2 }
const numbers: number[] = [1, 2];
${names.map(name => `type E_${name} = ${errors[name][0]};`).join("\n")}
`;
const blockOf = item => {
  const claimed =
    item.kind === "callback" ? `const claim: E_${item.check} = got; ` : "";
  const call = item.call.replace(
    "next",
    `got => { ${claimed}see(got); return succeed(1); }`,
  );
  return (
    `(error: E_${item.error}, tag: ${tags[item.tag]}, see: (got: unknown) => void) => `
    + `{ const body: Program<number, Failure<E_${item.error}>> = fail(error); `
    + `const result: ${typeOfResult(item)} = pipe(body, ${call}); return result; }`
  );
};

const typeOfError = Object.fromEntries(names.map(name => [name, `E_${name}`]));
const errorLines = valueLines(typeOfError, errorValues);
const tagLines = valueLines(tags, tagValues);
const { blocks, errorMakers, tagMakers } = await compile(headerFor, {
  blocks: cases.map(blockOf),
  errorMakers: errorLines.map(({ line }) => line),
  tagMakers: tagLines.map(({ line }) => line),
});
const { run } = await load("run.ts");
const { isFailure } = await load("signals.ts");

// TypeScript lets any number into a numeric enum member. An error that is false
// before the library sees it would prove nothing about the library.
const everyError = valuesFor(errorLines, errorMakers);
const errorsFor = name =>
  everyError(name).filter(({ value }) => errors[name][1](value));
const tagsFor = valuesFor(tagLines, tagMakers);
for (const name of names)
  assert.equal(errorsFor(name).length === 0, name === "Never", name);

const falseClaims = [];
const compiled = {};
let runs = 0;
cases.forEach((item, index) => {
  const make = blocks[index];
  if (!make) return;
  const key = `${item.recovery} ${item.kind}`;
  compiled[key] = (compiled[key] ?? 0) + 1;
  for (const error of errorsFor(item.error))
    for (const tag of tagsFor(item.tag)) {
      runs += 1;
      const seen = [];
      const exit = run(make(error.value, tag.value, got => seen.push(got)));
      const isTrueOf = value => errors[item.check][1](value);
      const holds = {
        pure: () => !isFailure(exit),
        callback: () => seen.every(isTrueOf),
        left: () => !isFailure(exit) || isTrueOf(exit.error),
      }[item.kind]();
      const group = `${item.error}, tag ${item.tag}, ${item.kind} ${item.check}`;
      const example = `${error.text} with ${tag.text}`;
      if (!holds) falseClaims.push({ group, example });
    }
});
conclude("recovery", { programs: cases.length, runs, compiled, falseClaims });
