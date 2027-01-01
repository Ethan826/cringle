// The functions of src/option.ts that have two forms, passed by name and called
// with an extra argument. Each case is a small program given to the compiler
// with the options of src/tsconfig.json, through test/by-name-programs.mjs.
// Each refused program has a corrected twin that compiles. Runs under
// `bun test` and `node --test`.
import { checkModule } from "./by-name-programs.mjs";
import { header } from "./option-header.mjs";

const number = "Option<number>";
checkModule({
  name: "option-by-name",
  header,
  functions: [
    {
      name: "match",
      subject: number,
      callback: "{ onNone: () => string; onSome: (n: number) => string }",
      output: "string",
    },
    {
      name: "map",
      subject: number,
      callback: "(n: number) => string",
      output: "Option<string>",
    },
    {
      name: "flatMap",
      subject: number,
      callback: "(n: number) => Option<string>",
      output: "Option<string>",
    },
  ],
  reducers: [
    { name: "map", type: number, start: "option", change: "(n: number) => n" },
    { name: "flatMap", type: number, start: "option", change: "half" },
  ],
  unknowns: [
    {
      name: "match",
      subject: "Option<unknown>",
      callback: "{ onNone: () => string; onSome: (x: unknown) => string }",
      output: "string",
    },
    {
      name: "map",
      subject: "Option<unknown>",
      callback: "(x: unknown) => string",
      output: "Option<string>",
    },
    {
      name: "flatMap",
      subject: "Option<unknown>",
      callback: "(x: unknown) => Option<string>",
      output: "Option<string>",
    },
  ],
});
