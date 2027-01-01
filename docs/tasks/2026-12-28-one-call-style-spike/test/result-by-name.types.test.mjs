// The functions of src/result.ts that have two forms, passed by name and called
// with an extra argument. Each case is a small program given to the compiler
// with the options of src/tsconfig.json, through test/by-name-programs.mjs.
// Each refused program has a corrected twin that compiles. Runs under
// `bun test` and `node --test`.
import { checkModule } from "./by-name-programs.mjs";
import { header } from "./result-header.mjs";

const number = "Option<number>";
const outcome = 'Result<number, "a">';
checkModule({
  name: "result-by-name",
  header,
  functions: [
    {
      name: "match",
      subject: outcome,
      callback:
        '{ onFailure: (e: "a") => string; onSuccess: (n: number) => string }',
      output: "string",
    },
    {
      name: "map",
      subject: outcome,
      callback: "(n: number) => string",
      output: 'Result<string, "a">',
    },
    {
      name: "flatMap",
      subject: outcome,
      callback: '(n: number) => Result<string, "b">',
      output: 'Result<string, "a" | "b">',
    },
    {
      name: "mapError",
      subject: outcome,
      callback: '(e: "a") => string',
      output: "Result<number, string>",
    },
    {
      name: "fromOption",
      subject: number,
      callback: "() => string",
      output: "Result<number, string>",
    },
  ],
  reducers: [
    { name: "map", type: outcome, start: "result", change: "(n: number) => n" },
    {
      name: "flatMap",
      type: 'Result<number, "a" | "big">',
      start: "result",
      change: "small",
    },
    {
      name: "mapError",
      type: outcome,
      start: "result",
      change: '(e: "a") => e',
    },
  ],
  unknowns: [
    {
      name: "match",
      subject: "Result<unknown, unknown>",
      callback:
        "{ onFailure: () => string; onSuccess: (x: unknown) => string }",
      output: "string",
    },
    {
      name: "map",
      subject: "Result<unknown, unknown>",
      callback: "(x: unknown) => string",
      output: "Result<string, unknown>",
    },
    {
      name: "flatMap",
      subject: "Result<unknown, unknown>",
      callback: "(x: unknown) => Result<string, unknown>",
      output: "Result<string, unknown>",
    },
    {
      name: "mapError",
      subject: "Result<unknown, unknown>",
      callback: "(e: unknown) => string",
      output: "Result<unknown, string>",
    },
    {
      name: "fromOption",
      subject: "Option<unknown>",
      callback: "() => string",
      output: "Result<unknown, string>",
    },
  ],
});
