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
  type Literal,
  fail,
  isFailure,
  isSuccess,
  type Result,
  succeed,
  type ValueOf,
} from "./result-core.ts";
import {
  needCase,
  needCases,
  needFunction,
  needSubject,
  wrongSubject,
} from "./arguments.ts";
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
type Cases<A, E, B, C> = {
  readonly onFailure: (error: E) => B;
  readonly onSuccess: (value: A) => C;
};
export function match<R extends AnyResult, B, C = B>(
  cases: Cases<ValueOf<R>, ErrorOf<R>, B, C>,
): (result: R) => B | C;
export function match<A, E, B, C = B>(
  cases: Cases<A, E, B, C>,
): (result: Result<A, E>) => B | C;
export function match<A, E, B, C>(cases: Cases<A, E, B, C>) {
  needCases("match", cases);
  return (result: Result<A, E>): B | C => {
    needSubject("match", "a result", result);
    return isSuccess(result)
      ? needCase("match", "onSuccess", cases.onSuccess).call(
          cases,
          result.value,
        )
      : isFailure(result)
        ? needCase("match", "onFailure", cases.onFailure).call(
            cases,
            result.error,
          )
        : wrongSubject("match", "a result", result);
  };
}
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
