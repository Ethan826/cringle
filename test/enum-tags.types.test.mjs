// The types of options and results written by hand whose tag is a member of
// a string enum. Such a tag counts as the tag that it equals at run time.
// Each case is a small program given to the compiler with the options of
// src/tsconfig.json, through the helpers in test/programs.mjs, and starts
// with the lines in test/result-header.mjs. Runs under `bun test` and
// `node --test`.
import { checkPrograms } from "./programs.mjs";
import { header } from "./result-header.mjs";

/** Lines that define the enums and the objects of the cases. */
const enums = [
  "import {",
  "  map as mapOption, type ValueOf as OptionValueOf,",
  '} from "../src/data/option.ts";',
  'declare enum Tag { Some = "Some", None = "None", Other = "Other" }',
  "declare enum Kind {",
  '  Success = "Success", Failure = "Failure", Other = "Other",',
  "}",
  "type Hand = { _tag: Tag.Some; value: number };",
  "declare const hand: Hand;",
  "type Won = { _tag: Kind.Success; value: number };",
  'type Lost = { _tag: Kind.Failure; error: "bad" };',
  "declare const outcome: Won | Lost;",
  "type Mixed = {",
  '  _tag: Kind.Success | Kind.Failure; value: number; error: "bad";',
  "};",
];

/** Each program that must compile, by the fact it shows. */
const accepted = {
  "an option with an enum tag for Some has its value type": [
    ...enums,
    "export const a: Equal<OptionValueOf<Hand>, number> = true;",
    "const b = pipe(hand, mapOption(n => {",
    "  const k: Equal<typeof n, number> = true;",
    "  void k;",
    "  return String(n);",
    "}));",
    "export const c: Equal<typeof b, Option<string>> = true;",
  ],
  "an enum tag for None or another value has no value type": [
    ...enums,
    "type Gone = { _tag: Tag.None; value: number };",
    "type Odd = { _tag: Tag.Other; value: number };",
    "export const a: Equal<OptionValueOf<Gone>, never> = true;",
    "export const b: Equal<OptionValueOf<Odd>, never> = true;",
  ],
  "a union of results with enum tags has its value and error types": [
    ...enums,
    "export const a: Equal<ValueOf<Won | Lost>, number> = true;",
    'export const b: Equal<ErrorOf<Won | Lost>, "bad"> = true;',
    "const c = pipe(outcome, map(n => n + 1));",
    'export const d: Equal<typeof c, Result<number, "bad">> = true;',
  ],
  "one result type whose tag is a union of enum members has both": [
    ...enums,
    "export const a: Equal<ValueOf<Mixed>, number> = true;",
    'export const b: Equal<ErrorOf<Mixed>, "bad"> = true;',
  ],
  "an enum tag that the field does not fit gives never": [
    ...enums,
    "type Early = { _tag: Kind.Failure; value: number };",
    "type Late = { _tag: Kind.Success; error: number };",
    "type Odd = { _tag: Kind.Other; value: number; error: number };",
    "export const a: Equal<ValueOf<Early>, never> = true;",
    "export const b: Equal<ErrorOf<Late>, never> = true;",
    "export const c: Equal<ValueOf<Odd>, never> = true;",
    "export const d: Equal<ErrorOf<Odd>, never> = true;",
  ],
  "a saved fromOption step keeps the value of an enum-tagged option": [
    ...enums,
    'const saved = fromOption(() => "none");',
    "const a = saved(hand);",
    'export const b: Equal<typeof a, Result<number, "none">> = true;',
    "const c = pipe(hand, saved);",
    'export const d: Equal<typeof c, Result<number, "none">> = true;',
  ],
};

checkPrograms({ name: "enum-tags", header, accepted, rejected: {} });
