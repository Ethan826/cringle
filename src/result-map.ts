import {
  type AnyResult,
  type ErrorOf,
  fail,
  isSuccess,
  type Result,
  succeed,
  type ValueOf,
} from "./result-core.ts";

/**
 * `map` with both arguments. Never calls `change` on a failure, which comes
 * back as the same object.
 */
const mapWith = <A, E, B>(
  result: Result<A, E>,
  change: (value: A) => B,
): Result<B, E> => (isSuccess(result) ? succeed(change(result.value)) : result);

/**
 * `flatMap` with both arguments. Never calls `next` on a failure, which
 * comes back as the same object.
 */
const flatMapWith = <A, E, B, F>(
  result: Result<A, E>,
  next: (value: A) => Result<B, F>,
): Result<B, E | F> => (isSuccess(result) ? next(result.value) : result);

/**
 * `mapError` with both arguments. Never calls `change` on a success, which
 * comes back as the same object.
 */
const mapErrorWith = <A, E, F>(
  result: Result<A, E>,
  change: (error: E) => F,
): Result<A, F> => (isSuccess(result) ? result : fail(change(result.error)));

/**
 * The function that the one-argument `map` returns. It has two call
 * signatures. TypeScript uses the first when somebody calls the function
 * later, and it gives the exact error type of the result passed in, `S`.
 * TypeScript uses the last one to infer types in a pipe, where it has to
 * read the input type `R` before the result is known. Both give a success
 * holding a `B`.
 */
type MapStep<R, B> = {
  <S extends R>(result: S): Result<B, ErrorOf<S>>;
  (result: R): Result<B, ErrorOf<R>>;
};

/**
 * The function that the one-argument `flatMap` returns, where `N` is the
 * type of the result of `next`. The first call signature gives the exact
 * error type of the result passed in, `S`, when somebody calls the function
 * later. TypeScript uses the last one to infer types in a pipe. In both, the
 * error type lists the errors of both steps.
 */
type FlatMapStep<R, N> = {
  <S extends R>(result: S): Result<ValueOf<N>, ErrorOf<S> | ErrorOf<N>>;
  (result: R): Result<ValueOf<N>, ErrorOf<R> | ErrorOf<N>>;
};

/**
 * The function that the one-argument `mapError` returns, where `F` is the
 * new error type. The first call signature gives the exact value type of
 * the result passed in, `S`, when somebody calls the function later.
 * TypeScript uses the last one to infer types in a pipe.
 */
type MapErrorStep<R, F> = {
  <S extends R>(result: S): Result<ValueOf<S>, F>;
  (result: R): Result<ValueOf<R>, F>;
};

/**
 * Takes `change` and returns a function that maps a result with any error
 * type, for use in a pipe, where TypeScript infers the input of `change`
 * from the result. Making that function calls nothing.
 */
export function map<R extends AnyResult, B>(
  change: (value: ValueOf<R>) => B,
): MapStep<R, B>;
/**
 * Takes `change` with a written input type, and returns a function that
 * maps a result with that value type and any error type. Making that
 * function calls nothing.
 */
export function map<A, B>(
  change: (value: A) => B,
): MapStep<Result<A, unknown>, B>;
/**
 * A success holding `change` of the value, or the failure itself, as the
 * same object. `change` runs once, with the value alone, and never for a
 * failure. Its result is kept as it is, so a result that it returns is
 * nested, not flattened. An error that it throws passes through as it is.
 * A union of results is accepted, and `change` takes the union of its value
 * types.
 */
export function map<R extends AnyResult, B>(
  result: R,
  change: (value: ValueOf<R>) => B,
): Result<B, ErrorOf<R>>;
export function map<A, E, B>(
  ...args: [(value: A) => B] | [Result<A, E>, (value: A) => B]
) {
  if (args.length === 2) return mapWith(...args);
  const [change] = args;
  return <D>(result: Result<A, D>) => mapWith(result, change);
}

/**
 * Takes `next` and returns a function that runs it on a result with any
 * error type, for use in a pipe, where TypeScript infers the input of
 * `next` from the result. The error type of that function's result lists
 * the errors of both steps. Making that function calls nothing.
 */
export function flatMap<R extends AnyResult, N extends AnyResult>(
  next: (value: ValueOf<R>) => N,
): FlatMapStep<R, N>;
/**
 * Takes `next` with a written input type, and returns a function that runs
 * it on a result with that value type and any error type. The error type
 * lists the errors of both steps. Making that function calls nothing.
 */
export function flatMap<A, N extends AnyResult>(
  next: (value: A) => N,
): FlatMapStep<Result<A, unknown>, N>;
/**
 * The result that `next` returns for the value of a success, or the
 * failure itself, as the same object, so the first failure wins. `next`
 * runs once, with the value alone, and never for a failure. `next` may
 * return a union of results, and the value type and the error type take
 * every member into account. The error type lists the errors of both
 * steps. A `next` that always throws adds neither a value nor an error. An
 * error that `next` throws passes through as it is and does not become a
 * failure.
 */
export function flatMap<R extends AnyResult, N extends AnyResult>(
  result: R,
  next: (value: ValueOf<R>) => N,
): Result<ValueOf<N>, ErrorOf<R> | ErrorOf<N>>;
export function flatMap<A, E, B, F>(
  ...args:
    [(value: A) => Result<B, F>] | [Result<A, E>, (value: A) => Result<B, F>]
) {
  if (args.length === 2) return flatMapWith(...args);
  const [next] = args;
  return <D>(result: Result<A, D>) => flatMapWith(result, next);
}

/**
 * Takes `change` and returns a function that changes the error of a result
 * with any value type, for use in a pipe, where TypeScript infers the input
 * of `change` from the result. The new error keeps its exact type, as in
 * `fail`. Making that function calls nothing.
 */
export function mapError<R extends AnyResult, const F>(
  change: (error: ErrorOf<R>) => F,
): MapErrorStep<R, F>;
/**
 * Takes `change` with a written input type, and returns a function that
 * changes the error of a result with that error type and any value type.
 * The new error keeps its exact type, as in `fail`. Making that function
 * calls nothing.
 */
export function mapError<E, const F>(
  change: (error: E) => F,
): MapErrorStep<Result<unknown, E>, F>;
/**
 * A failure holding `change` of the error, or the success itself, as the
 * same object. `change` runs once, with the error alone, and never for a
 * success. The new error keeps its exact type, as in `fail`. An error that
 * `change` throws passes through as it is. A union of results is accepted,
 * and `change` takes the union of its error types.
 */
export function mapError<R extends AnyResult, const F>(
  result: R,
  change: (error: ErrorOf<R>) => F,
): Result<ValueOf<R>, F>;
export function mapError<A, E, F>(
  ...args: [(error: E) => F] | [Result<A, E>, (error: E) => F]
) {
  if (args.length === 2) return mapErrorWith(...args);
  const [change] = args;
  return <D>(result: Result<D, E>) => mapErrorWith(result, change);
}
