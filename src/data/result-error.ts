import {
  needFunction,
  needSubject,
  wrongSubject,
} from "../generic/arguments.ts";
import {
  type AnyResult,
  type ErrorOf,
  type Exact,
  fail,
  isFailure,
  isSuccess,
  type Literal,
  type Result,
  type ValueOf,
} from "./result-core.ts";

/**
 * Takes `change` and returns a step that changes the error of a result. In
 * a pipe, TypeScript reads the input of `change` from the result, which may
 * be a union of results. The step gives a failure holding `change` of the
 * error, or the success itself, as the same object. `change` runs once, with
 * the error alone, and never for a success. The new error keeps its exact
 * type, as in `fail`, and is the same object that `change` returns. An error
 * that `change` throws passes through as it is. Making the step calls
 * nothing, and throws a `TypeError` if `change` is not a function. The step
 * throws a `TypeError` for a subject that is not a result.
 *
 * If you save a step outside a pipe and `change` is generic, as in
 * `mapError(fail)`, the type that the step returns may contain `unknown`.
 * TypeScript cannot read the input of `change` there.
 */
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
/**
 * Takes `change` with a written input type, and returns a step that changes
 * the error of a result with that error type and any value type. It
 * behaves as the signature above.
 */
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
