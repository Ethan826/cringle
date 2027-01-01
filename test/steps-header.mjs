// The header that several tests of types share, such as
// test/saved.types.test.mjs. It imports both modules whole, because each has a
// `ValueOf`, and declares the subjects of the cases. This file holds no test of
// its own.
import { helperLines } from "./programs.mjs";

/** The lines that every program starts with. */
export const header = [
  'import * as O from "../src/data/option.ts";',
  'import * as R from "../src/data/result.ts";',
  ...helperLines,
  "declare const o: O.Option<number>;",
  "declare const u: O.Option<number> | O.Option<string>;",
  'declare const r: R.Result<number, "a">;',
  'declare const w: R.Result<number, "a"> | R.Result<string, "b">;',
  'type A = { _tag: "A" };',
  'type B = { _tag: "B" };',
  "declare const ab: R.Result<number, A> | R.Result<string, B>;",
];
