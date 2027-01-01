import {
  type InputOf,
  needFunction,
  needSubject,
  wrongSubject,
} from "../generic/arguments.ts";
import {
  type AnyResult,
  type ErrorOf,
  isFailure,
  isSuccess,
  type Result,
  succeed,
  type ValueOf,
} from "./result-core.ts";

/**
 * Takes `change` and returns a step that maps a result. In a pipe,
 * TypeScript reads the input of `change` from the result, which may be a
 * union of results. The step gives a success holding `change` of the value,
 * or the failure itself, as the same object. `change` runs once, with the
 * value alone, and never for a failure. Its result is kept as it is, so a
 * result that it returns ends up inside the new success. An error that it
 * throws passes through as it is. Making the step calls nothing, and throws
 * a `TypeError` if `change` is not a function. The step throws a `TypeError`
 * for a subject that is not a result.
 *
 * If you save a step outside a pipe and `change` is generic, as in
 * `map(succeed)`, the type that the step returns may contain `unknown`.
 * TypeScript cannot read the input of `change` there.
 */
export function map<R extends AnyResult, B>(
  change: (value: ValueOf<R>) => B,
): {
  <S extends R>(result: S): Result<B, ErrorOf<S>>;
  (result: R): Result<B, ErrorOf<R>>;
};
/**
 * Takes `change` with a written input type, and returns a step that maps a
 * result with that value type and any error type. It behaves as the
 * signature above.
 */
export function map<A, B>(
  change: (value: A) => B,
): <R extends Result<A, unknown>>(result: R) => Result<B, ErrorOf<R>>;
export function map<A, B>(change: (value: A) => B) {
  needFunction("map", change);
  return <E>(result: Result<A, E>): Result<B, E> => {
    needSubject("map", "a result", result);
    return isSuccess(result)
      ? succeed(change(result.value))
      : isFailure(result)
        ? result
        : wrongSubject("map", "a result", result);
  };
}

/**
 * Takes `next` and returns a step that runs it on a result. In a pipe,
 * TypeScript reads the input of `next` from the result, which may be a union
 * of results. The step gives the result that `next` returns for the value
 * of a success, or the failure itself, as the same object, so the first
 * failure wins. `next` runs once, with the value alone, and never for a
 * failure. It may return a union of results, and the value type and the
 * error type take every member into account, so an error that it writes
 * with `fail` keeps its tag. A `next` that always throws adds neither a
 * value nor an error. An error that `next` throws passes through as it is
 * and does not become a failure. Making the step calls nothing, and throws a
 * `TypeError` if `next` is not a function. The step throws a `TypeError` for
 * a subject that is not a result.
 *
 * If you save a step outside a pipe and `next` is generic, as in
 * `flatMap(succeed)`, the type that the step returns may contain `unknown`.
 * TypeScript cannot read the input of `next` there.
 */
export function flatMap<R extends AnyResult, N extends AnyResult, B = never>(
  next: (value: ValueOf<R>) => N & Result<B, unknown>,
): {
  <S extends R>(result: S): Result<B | ValueOf<N>, ErrorOf<S> | ErrorOf<N>>;
  (result: R): Result<B | ValueOf<N>, ErrorOf<R> | ErrorOf<N>>;
};
/**
 * Takes `next` as a whole function type, for a `next` that TypeScript
 * cannot split into one result type, such as a choice between two
 * functions. It behaves as the signature above.
 */
export function flatMap<
  R extends AnyResult,
  G extends (value: ValueOf<R>) => AnyResult,
>(
  next: G,
): {
  <S extends R>(
    result: S,
  ): Result<ValueOf<ReturnType<G>>, ErrorOf<S> | ErrorOf<ReturnType<G>>>;
  (
    result: R,
  ): Result<ValueOf<ReturnType<G>>, ErrorOf<R> | ErrorOf<ReturnType<G>>>;
};
/**
 * Takes `next` and reads its result type as a whole. It behaves as the
 * first signature.
 */
export function flatMap<R extends AnyResult, N extends AnyResult>(
  next: (value: ValueOf<R>) => N,
): {
  <S extends R>(result: S): Result<ValueOf<N>, ErrorOf<S> | ErrorOf<N>>;
  (result: R): Result<ValueOf<N>, ErrorOf<R> | ErrorOf<N>>;
};
/**
 * Takes `next` with a written input type, and returns a step that runs it on
 * a result with that value type and any error type. It behaves as the first
 * signature.
 */
export function flatMap<
  A,
  B = never,
  F = never,
  N extends AnyResult = Result<B, F>,
>(
  next: (value: A) => N | Result<B, F>,
): <R extends Result<A, unknown>>(
  result: R,
) => Result<B | ValueOf<N>, ErrorOf<R> | F | ErrorOf<N>>;
/**
 * Takes `next` with a written input type as a whole function type, such as
 * a choice between two functions that return different results, and returns
 * a step that runs it on a result with that value type and any error type.
 * It behaves as the first signature.
 */
export function flatMap<G extends (value: never) => AnyResult>(
  next: G,
): <R extends Result<InputOf<G>, unknown>>(
  result: R,
) => Result<ValueOf<ReturnType<G>>, ErrorOf<R> | ErrorOf<ReturnType<G>>>;
export function flatMap<A, B, F>(next: (value: A) => Result<B, F>) {
  needFunction("flatMap", next);
  return <E>(result: Result<A, E>): Result<B, E | F> => {
    needSubject("flatMap", "a result", result);
    return isSuccess(result)
      ? next(result.value)
      : isFailure(result)
        ? result
        : wrongSubject("flatMap", "a result", result);
  };
}
