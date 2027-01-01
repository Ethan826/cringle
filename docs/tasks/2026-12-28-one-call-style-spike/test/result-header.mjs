// The header that the type tests of src/result.ts share. Every program in
// those tests starts with these lines. This file holds no test of its own.
import { helperLines } from "./programs.mjs";

/** The lines that every program starts with. */
export const header = [
  "import {",
  "  fail, flatMap, fromOption, isFailure, isSuccess, map, mapError, match,",
  "  succeed, type Result,",
  '} from "../src/result.ts";',
  'import { some, type Option } from "../src/option.ts";',
  ...helperLines,
  'declare const result: Result<number, "a">;',
  "declare const option: Option<number>;",
  "declare const text: string;",
  "declare const flag: boolean;",
  'type Ok = Extract<Result<number, "a">, { readonly value: unknown }>;',
  'type Bad = Extract<Result<number, "a">, { readonly error: unknown }>;',
  'type Exact = { readonly kind: "b"; readonly count: 1 };',
  'type Low = { readonly _tag: "Low" };',
  'type High = { readonly _tag: "High"; readonly max: 9 };',
  "const check = (n: number) =>",
  "  n < 0",
  '    ? fail({ _tag: "Low" })',
  "    : n > 9",
  '      ? fail({ _tag: "High", max: 9 })',
  "      : succeed(n);",
  "const checked = check(1);",
  'const choice = flag ? succeed(1) : succeed("x");',
  'const either = flag ? some(1) : some("x");',
  "declare const boom: (n: number) => never;",
  "const show = (n: number) => String(n);",
  "const box = <T>(value: T): T[] => [value];",
  'const small = (n: number) => (n > 9 ? fail("big") : succeed(n));',
  'type Shape = { kind: "circle"; r: number } | { kind: "dot" };',
  'type Status = "ok" | "bad";',
];
