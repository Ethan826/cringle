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
import { needFunction, needSubject, wrongSubject } from "./arguments.ts";
export function mapError<
  R extends AnyResult,
  F extends Exact<L>,
  L extends Literal = Literal,
>(
  change: (error: ErrorOf<R>) => F,
): {
  <S extends R>(result: S): Result<ValueOf<S>, F>;
  (result: R): Result<ValueOf<R>, F>;
};
export function mapError<E, F extends Exact<L>, L extends Literal = Literal>(
  change: (error: E) => F,
): <R extends Result<unknown, E>>(result: R) => Result<ValueOf<R>, F>;
export function mapError<E, F>(change: (error: E) => F) {
  needFunction("mapError", change);
  return <A>(result: Result<A, E>): Result<A, F> => {
    needSubject("mapError", "a result", result);
    return isSuccess(result)
      ? result
      : isFailure(result)
        ? fail(change(result.error))
        : wrongSubject("mapError", "a result", result);
  };
}
