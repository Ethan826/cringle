// The header that the type tests of src/option.ts share. Every program in
// those tests starts with these lines. This file holds no test of its own.
import { helperLines } from "./programs.mjs";

/** The lines that every program starts with. */
export const header = [
  "import {",
  "  flatMap, fromNullishOr, isNone, isSome, map, match, none, some,",
  "  type Option,",
  '} from "../src/option.ts";',
  ...helperLines,
  "declare const option: Option<number>;",
  "declare const nullable: string | null | undefined;",
  "type Absent = Exclude<Option<number>, { readonly value: unknown }>;",
  "type Present = Extract<Option<number>, { readonly value: unknown }>;",
  "declare const flag: boolean;",
  'const either = flag ? some(1) : some("x");',
  "type Text = Option<string>;",
  "type Both = Option<string | number>;",
  "type Lists = Option<(string | number)[]>;",
  'const label = (n: number) => (n > 9 ? some("many") : some(n));',
  "const show = (n: number) => String(n);",
  "const anyText = (x: string | number) => String(x);",
  "const half = (n: number) => (n % 2 === 0 ? some(n / 2) : none());",
  "const box = <T>(value: T): T[] => [value];",
  "declare const boom: (n: number) => never;",
  'type Shape = { kind: "circle"; r: number } | { kind: "dot" };',
  'type Status = "ok" | "bad";',
];
