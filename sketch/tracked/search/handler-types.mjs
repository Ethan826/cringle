// Searches for a handler that compiles and whose type is false.
//
// It combines operation types, program types and claims, for handle and
// handleWith. A claim says that no request is left, that the clause gets a
// certain input, or that the program returns a certain type. Each line that
// compiles runs with every operation, program and answer that TypeScript lets
// in. This is evidence for claims C6 and C7.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { compile, conclude, library, load, mine } from "./compiled.mjs";
import { valueLines, valuesFor } from "./compiled.mjs";

// Older versions had symbols for keys. Their factory made two operations with
// one type, which is finding F33.
const handlerFile = readFileSync(join(library, "handler.ts"), "utf8");
const hasSymbols = handlerFile.includes("K extends symbol");
const declarations = hasSymbols
  ? `
const LeftKey: unique symbol = Symbol("left");
const RightKey: unique symbol = Symbol("right");
const OtherKey: unique symbol = Symbol("other");
const left = make(LeftKey, "left");
const right = make(RightKey, "right");
const other = makeOther(OtherKey, "other");
const channel = () => {
  const key: unique symbol = Symbol("channel");
  return make(key, "channel");
};
const second = channel();
`
  : `
const left = make("left");
const right = make("right");
const other = makeOther("other");
const channel = () => make("channel");
`;
const headerFor = root => `
import { pipe } from "${root("../do/pipe.ts")}";
import { succeed, type Program } from "${root("program.ts")}";
import { handle, handleWith, operation, type Operation } from "${root("handler.ts")}";
import type { Request } from "${root("signals.ts")}";
const make = operation<string, number>();
const makeOther = operation<string | number, number | string>();
${declarations}
const first = channel();
`;

const isText = value => typeof value === "string";
const isNumber = value => typeof value === "number";
const values = {
  string: isText,
  number: isNumber,
  '"t"': value => value === "t",
  "string | number": value => isText(value) || isNumber(value),
};
const keys = hasSymbols
  ? {
      Left: "typeof LeftKey",
      Either: "typeof LeftKey | typeof RightKey",
      Wide: "symbol",
    }
  : {
      Left: '"left"',
      Either: '"left" | "right"',
      Wide: "string",
      Pattern: "`l${string}`",
    };
const shapes = [
  ["string", "number"],
  ['"t"', "number"],
  ["string", "string | number"],
  ["string | number", "string | number"],
];
const operations = {
  left: ["typeof left", "number"],
  right: ["typeof right", "number"],
  other: ["typeof other", "string | number"],
  first: ["typeof first", "number"],
};
const requests = {
  left: "ReturnType<typeof left>",
  right: "ReturnType<typeof right>",
  other: "ReturnType<typeof other>",
  first: "ReturnType<typeof first>",
};
for (const [name, key] of Object.entries(keys))
  for (const [input, answer] of shapes) {
    const types = `<${key}, ${input}, ${answer}>`;
    const title = `${name} (${input}) => ${answer}`;
    operations[title] = [`Operation${types}`, answer];
    requests[title] = `Program<${answer}, Request${types}>`;
  }
const handlers = {
  handle: "handle(op, answer)",
  handleWith:
    "handleWith(op, () => ({ answer, result: (value: Value) => value }))",
};
const claims = [
  { kind: "pure", check: "" },
  ...Object.keys(values).map(check => ({ kind: "input", check })),
  ...Object.keys(values).map(check => ({ kind: "result", check })),
];
const typeOfResult = ({ kind, check }) => {
  if (kind === "pure") return "Program<unknown, never>";
  return `Program<${kind === "result" ? check : "unknown"}, unknown>`;
};
const cases = [];
for (const operation of mine(Object.keys(operations)))
  for (const source of Object.keys(requests))
    for (const claim of claims)
      for (const handler of Object.keys(handlers))
        cases.push({ operation, source, handler, ...claim });

// The clause is written inside the call, so TypeScript infers its input.
const blockOf = ({ operation, source, handler, kind, check }) => {
  const [type, answer] = operations[operation];
  const claimed = kind === "input" ? `const claim: ${check} = input; ` : "";
  const clause = `input => { ${claimed}see(input); return succeed(given); }`;
  const call = handlers[handler]
    .replace("Value", `Out<${requests[source]}>`)
    .replace(handler === "handle" ? "answer)" : "answer,", match =>
      match.replace(
        "answer",
        handler === "handle" ? clause : `answer: ${clause}`,
      ),
    );
  return (
    `(op: ${type}, source: ${requests[source]}, given: ${answer}, see: (got: unknown) => void) => `
    + `{ const result: ${typeOfResult({ kind, check })} = pipe(source, ${call}); return result; }`
  );
};
const operationLines = valueLines(
  Object.fromEntries(
    Object.entries(operations).map(([name, [type]]) => [name, type]),
  ),
  ["left", "right", "other", "first", ...(hasSymbols ? ["second"] : [])],
);
const sourceLines = valueLines(requests, [
  'left("t")',
  'left("free")',
  'right("t")',
  'other("t")',
  "other(1)",
  'first("t")',
  ...(hasSymbols ? ['second("t")'] : []),
]);
const { blocks, operationMakers, sourceMakers } = await compile(
  root =>
    `${headerFor(root)}type Out<P> = P extends Program<infer A, unknown> ? A : never;\n`,
  {
    blocks: cases.map(blockOf),
    operationMakers: operationLines.map(({ line }) => line),
    sourceMakers: sourceLines.map(({ line }) => line),
  },
);
const { runSyncExit } = await load("run.ts");
const { isDefect, isDone } = await load("exit.ts");
const operationsFor = valuesFor(operationLines, operationMakers);
const sourcesFor = valuesFor(sourceLines, sourceMakers);
const answersFor = type => (type === "number" ? [5] : [5, "five"]);

const falseClaims = [];
const compiled = {};
let runs = 0;
cases.forEach((item, index) => {
  const make = blocks[index];
  if (!make) return;
  const key = `${item.handler} ${item.kind}`;
  compiled[key] = (compiled[key] ?? 0) + 1;
  for (const operation of operationsFor(item.operation))
    for (const source of sourcesFor(item.source))
      for (const answer of answersFor(operations[item.operation][1])) {
        runs += 1;
        const seen = [];
        const exit = runSyncExit(
          make(operation.value, source.value, answer, got => seen.push(got)),
        );
        const isTrueOf = value => values[item.check](value);
        const holds = {
          pure: () => !isDefect(exit),
          input: () => seen.every(isTrueOf),
          result: () => !isDone(exit) || isTrueOf(exit.value),
        }[item.kind]();
        const group = `${item.handler}, ${item.operation} on ${item.source}, ${item.kind} ${item.check}`;
        const example = `${operation.text} on ${source.text}, answering ${answer}`;
        if (!holds) falseClaims.push({ group, example });
      }
});
conclude("handlers", { programs: cases.length, runs, compiled, falseClaims });
