// The tables that test/steps.test.mjs uses for the eight functions that take
// a callback and return a step. This file holds no test of its own.
import { isDeepStrictEqual } from "node:util";
import * as O from "../src/data/option.ts";
import * as R from "../src/data/result.ts";

/** Objects that the subjects hold, so that a test can compare them. */
const value = { held: "value" };
const error = { held: "error" };

/**
 * For each function: its name, the function itself, how its callback
 * becomes its argument, a subject on which the callback runs, one on which
 * it does not, what the callback must get, what it returns, and whether its
 * subject is an option or a result. For `match`, the argument also takes the
 * other case, so that a test can watch both.
 */
const rows = [
  {
    label: "Option.map",
    raw: O.map,
    applies: O.some(value),
    skips: O.none(),
    inside: [value],
  },
  {
    label: "Option.flatMap",
    raw: O.flatMap,
    applies: O.some(value),
    skips: O.none(),
    inside: [value],
    returns: O.none(),
  },
  {
    label: "Option.match",
    raw: O.match,
    argument: (callback, other = () => "none") => ({
      onNone: other,
      onSome: callback,
    }),
    applies: O.some(value),
    skips: O.none(),
    inside: [value],
  },
  {
    label: "Result.map",
    raw: R.map,
    applies: R.succeed(value),
    skips: R.fail(error),
    inside: [value],
  },
  {
    label: "Result.flatMap",
    raw: R.flatMap,
    applies: R.succeed(value),
    skips: R.fail(error),
    inside: [value],
    returns: R.succeed(0),
  },
  {
    label: "Result.match",
    raw: R.match,
    argument: (callback, other = () => "failure") => ({
      onFailure: other,
      onSuccess: callback,
    }),
    applies: R.succeed(value),
    skips: R.fail(error),
    inside: [value],
  },
  {
    label: "Result.mapError",
    raw: R.mapError,
    applies: R.fail(error),
    skips: R.succeed(value),
    inside: [error],
  },
  {
    label: "Result.fromOption",
    raw: R.fromOption,
    applies: O.none(),
    skips: O.some(value),
    inside: [],
  },
];

const takesOption = ({ label }) =>
  label.startsWith("Option") || label === "Result.fromOption";

/** The rows, each with its `name`, `argument` and `make`. */
export const functions = rows.map(row => {
  const argument = row.argument ?? (callback => callback);
  return {
    ...row,
    name: row.label.split(".")[1],
    argument,
    make: (callback, other) => row.raw(argument(callback, other)),
  };
});

/** Values that are not functions, as a callback or a case. */
export const notFunctions = [undefined, null, 5, "x", {}];

/**
 * Subjects that are neither case of the type that a function takes: also a
 * result where it takes an option, and an option where it takes a result.
 */
export const wrongSubjects = each => [
  undefined,
  null,
  () => 0,
  5,
  {},
  { _tag: "Other" },
  ...(takesOption(each) ? [R.succeed(1), R.fail("a")] : [O.some(1), O.none()]),
];

/**
 * Plain objects written by hand, with no help from the library: one on
 * which the callback of the function runs, and one on which it does not.
 */
export const handWritten = each => {
  const some = { _tag: "Some", value };
  const none = { _tag: "None" };
  const success = { _tag: "Success", value };
  const failure = { _tag: "Failure", error };
  if (each.name === "fromOption") return [none, some];
  if (each.name === "mapError") return [failure, success];
  return takesOption(each) ? [some, none] : [success, failure];
};

/** What a callback returns, compared by identity. */
const returned = Symbol("returned");
const nextOption = O.some(returned);
const nextResult = R.succeed(returned);

/** What the case of `match` that does not fit returns. */
export const otherReturned = Symbol("other");

/** A check that the step gave the very object `expected`. */
const identical = expected => got => Object.is(got, expected);

/**
 * A check that the step gave an option or a result equal to `expected`,
 * whose content is the very object inside `expected`.
 */
const equal = expected => got =>
  isDeepStrictEqual(got, expected)
  && Object.is(got.value, expected.value)
  && Object.is(got.error, expected.error);

/**
 * True when two steps gave the same: the very same object, or an option or a
 * result equal to `expected` whose content is the very same object.
 */
export const sameOutcome = (got, expected) =>
  Object.is(got, expected) || equal(expected)(got);

/**
 * True when two records of calls match: the same number of calls in each
 * list, each with the very same arguments, compared with `Object.is`.
 */
export const sameCalls = (got, expected) =>
  got.length === expected.length
  && got.every(
    (list, index) =>
      list.length === expected[index].length
      && list.every(
        (args, call) =>
          args.length === expected[index][call].length
          && args.every((arg, place) =>
            Object.is(arg, expected[index][call][place]),
          ),
      ),
  );

/**
 * For each function: what its callback returns, and, from the hand-written
 * subject, the check of what the step gives for the subject on which the
 * callback runs, and for the one on which it does not.
 */
export const handWrittenOutcomes = {
  "Option.map": {
    returns: returned,
    applies: () => equal(O.some(returned)),
    skips: () => equal(O.none()),
  },
  "Option.flatMap": {
    returns: nextOption,
    applies: () => identical(nextOption),
    skips: () => equal(O.none()),
  },
  "Option.match": {
    returns: returned,
    applies: () => identical(returned),
    skips: () => identical(otherReturned),
  },
  "Result.map": {
    returns: returned,
    applies: () => equal(R.succeed(returned)),
    skips: identical,
  },
  "Result.flatMap": {
    returns: nextResult,
    applies: () => identical(nextResult),
    skips: identical,
  },
  "Result.match": {
    returns: returned,
    applies: () => identical(returned),
    skips: () => identical(otherReturned),
  },
  "Result.mapError": {
    returns: returned,
    applies: () => equal(R.fail(returned)),
    skips: identical,
  },
  "Result.fromOption": {
    returns: returned,
    applies: () => equal(R.fail(returned)),
    skips: subject => equal(R.succeed(subject.value)),
  },
};

/** True for a `TypeError` whose message starts with the function's name. */
export const isNamedTypeError = name => thrown =>
  thrown instanceof TypeError && thrown.message.startsWith(`${name} needs`);
