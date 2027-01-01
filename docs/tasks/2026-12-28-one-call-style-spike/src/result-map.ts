import {
  type AnyResult,
  type ErrorOf,
  fail,
  isFailure,
  isSuccess,
  type Result,
  succeed,
  type ValueOf,
} from "./result-core.ts";
import { needFunction, needSubject, wrongSubject } from "./arguments.ts";
export function map<R extends AnyResult, B>(
  change: (value: ValueOf<R>) => B,
): {
  <S extends R>(result: S): Result<B, ErrorOf<S>>;
  (result: R): Result<B, ErrorOf<R>>;
};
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
export function flatMap<R extends AnyResult, N extends AnyResult, B = never>(
  next: (value: ValueOf<R>) => N & Result<B, unknown>,
): {
  <S extends R>(result: S): Result<B | ValueOf<N>, ErrorOf<S> | ErrorOf<N>>;
  (result: R): Result<B | ValueOf<N>, ErrorOf<R> | ErrorOf<N>>;
};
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
export function flatMap<R extends AnyResult, N extends AnyResult>(
  next: (value: ValueOf<R>) => N,
): {
  <S extends R>(result: S): Result<ValueOf<N>, ErrorOf<S> | ErrorOf<N>>;
  (result: R): Result<ValueOf<N>, ErrorOf<R> | ErrorOf<N>>;
};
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
