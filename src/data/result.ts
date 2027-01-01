import {
  needCase,
  needCases,
  needFunction,
  needSubject,
  wrongSubject,
} from "../generic/arguments.ts";
import {
  type AnyOption,
  isNone,
  isSome,
  type Option,
  type ValueOf as PresentValueOf,
} from "./option-core.ts";
import {
  type AnyResult,
  type ErrorOf,
  type Exact,
  fail,
  isFailure,
  isSuccess,
  type Literal,
  type Result,
  succeed,
  type ValueOf,
} from "./result-core.ts";

export {
  fail,
  isFailure,
  isSuccess,
  type Result,
  succeed,
} from "./result-core.ts";
export type { AnyResult, ErrorOf, ValueOf } from "./result-core.ts";
export { mapError } from "./result-error.ts";
export { flatMap, map } from "./result-map.ts";

/**
 * The two cases that `match` chooses between. `onFailure` takes the error
 * and `onSuccess` takes the value. Their results may differ in type.
 */
type Cases<A, E, B, C> = {
  readonly onFailure: (error: E) => B;
  readonly onSuccess: (value: A) => C;
};

/**
 * Takes the cases and returns a step that matches a result. In a pipe,
 * TypeScript reads the inputs of the cases from the result, which may be a
 * union of results. The step calls `onSuccess` with the value of a success,
 * or `onFailure` with the error of a failure, and returns its result
 * unchanged. It reads only the case that applies, and calls it as a method
 * of the cases, so the cases are its `this`. An error that a case throws
 * passes through as it is. Making the step reads no case, and throws a
 * `TypeError` if the cases are `undefined` or `null`. The step throws a
 * `TypeError` for a subject that is not a result, and for a case that
 * applies and is not a function.
 */
export function match<R extends AnyResult, B, C = B>(
  cases: Cases<ValueOf<R>, ErrorOf<R>, B, C>,
): (result: R) => B | C;
/**
 * Takes cases whose inputs have written types, and returns a step that
 * matches a result with that value and error type. It behaves as the
 * signature above.
 */
export function match<A, E, B, C = B>(
  cases: Cases<A, E, B, C>,
): (result: Result<A, E>) => B | C;
export function match<A, E, B, C>(cases: Cases<A, E, B, C>) {
  needCases("match", cases);
  return (result: Result<A, E>): B | C => {
    needSubject("match", "a result", result);
    if (isSuccess(result)) {
      needCase("match", "onSuccess", cases.onSuccess);
      return cases.onSuccess(result.value);
    }
    if (isFailure(result)) {
      needCase("match", "onFailure", cases.onFailure);
      return cases.onFailure(result.error);
    }
    return wrongSubject("match", "a result", result);
  };
}

/**
 * Takes `onNone` and returns a step that turns an option into a result. The
 * option may be a union of options. The step gives a success holding the
 * value of a present option, whatever it is, even `undefined`. For an
 * absent option, it gives a failure holding what `onNone` returns, as the
 * same object. `onNone` runs once, with no argument, and only for an absent
 * option. The error keeps its exact type, as in `fail`. An error that
 * `onNone` throws passes through as it is. Making the step calls nothing,
 * and throws a `TypeError` if `onNone` is not a function. The step throws a
 * `TypeError` for a subject that is not an option.
 */
export function fromOption<E extends Exact<L>, L extends Literal = Literal>(
  onNone: () => E,
): <O extends AnyOption>(option: O) => Result<PresentValueOf<O>, E>;
export function fromOption<E>(onNone: () => E) {
  needFunction("fromOption", onNone);
  return <A>(option: Option<A>): Result<A, E> => {
    needSubject("fromOption", "an option", option);
    return isSome(option)
      ? succeed(option.value)
      : isNone(option)
        ? fail(onNone())
        : wrongSubject("fromOption", "an option", option);
  };
}
