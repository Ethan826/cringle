import { readFileSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
// Load the sketch without running its examples or benchmarks.
const source = readFileSync(
  new URL("../../sketch/effects.ts", import.meta.url),
  "utf8",
);
const core = source.slice(
  source.indexOf("interface Op"),
  source.indexOf("const total"),
);
export const sketch = Function(
  stripTypeScriptTypes(core)
    + "\nreturn {gen, price, handle, run, fail, abort}",
)();
