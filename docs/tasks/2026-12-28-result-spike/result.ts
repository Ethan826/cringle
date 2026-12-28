import { isSome, type Option } from "../../../src/option.ts";

/** The successful case of a result, holding `value`. */
type Success<A> = { readonly _tag: "Success"; readonly value: A };

/** The failed case of a result, holding the reason in `error`. */
type Failure<E> = { readonly _tag: "Failure"; readonly error: E };

/** A success with a value of type `A`, or a failure with a reason `E`. */
export type Result<A, E> = Success<A> | Failure<E>;

/** The two cases that `match` chooses between. */
type Cases<A, E, B, C> = {
  readonly onFailure: (error: E) => B;
  readonly onSuccess: (value: A) => C;
};

/** A result that succeeded with `value`. */
export const succeed = <A>(value: A): Result<A, never> =>
  Object.freeze({ _tag: "Success", value });

/** A result that failed because of `error`, whose literal type is kept. */
export const fail = <const E>(error: E): Result<never, E> =>
  Object.freeze({ _tag: "Failure", error });

/** True for a success. */
export const isSuccess = <A, E>(result: Result<A, E>): result is Success<A> =>
  result._tag === "Success";

/** True for a failure. */
export const isFailure = <A, E>(result: Result<A, E>): result is Failure<E> =>
  result._tag === "Failure";

const matchWith = <A, E, B, C>(
  result: Result<A, E>,
  cases: Cases<A, E, B, C>,
): B | C =>
  isSuccess(result)
    ? cases.onSuccess(result.value)
    : cases.onFailure(result.error);

const flatMapWith = <A, E, B, F>(
  result: Result<A, E>,
  next: (value: A) => Result<B, F>,
): Result<B, E | F> => (isSuccess(result) ? next(result.value) : result);

const mapWith = <A, E, B>(
  result: Result<A, E>,
  change: (value: A) => B,
): Result<B, E> => (isSuccess(result) ? succeed(change(result.value)) : result);

const mapErrorWith = <A, E, F>(
  result: Result<A, E>,
  change: (error: E) => F,
): Result<A, F> => (isSuccess(result) ? result : fail(change(result.error)));

const fromOptionWith = <A, E>(
  option: Option<A>,
  onNone: () => E,
): Result<A, E> => (isSome(option) ? succeed(option.value) : fail(onNone()));

/** Piped. */
export function match<A, E, B, C = B>(
  cases: Cases<A, E, B, C>,
): (result: Result<A, E>) => B | C;
/** Direct. */
export function match<A, E, B, C = B>(
  result: Result<A, E>,
  cases: Cases<A, E, B, C>,
): B | C;
export function match<A, E, B, C>(
  ...args: [Cases<A, E, B, C>] | [Result<A, E>, Cases<A, E, B, C>]
) {
  if (args.length === 2) return matchWith(...args);
  const [cases] = args;
  return (result: Result<A, E>) => matchWith(result, cases);
}

/** Piped. */
export function map<A, B>(
  change: (value: A) => B,
): <E>(result: Result<A, E>) => Result<B, E>;
/** Direct. */
export function map<A, E, B>(
  result: Result<A, E>,
  change: (value: A) => B,
): Result<B, E>;
export function map<A, E, B>(
  ...args: [(value: A) => B] | [Result<A, E>, (value: A) => B]
) {
  if (args.length === 2) return mapWith(...args);
  const [change] = args;
  return <D>(result: Result<A, D>) => mapWith(result, change);
}

/** Piped. */
export function flatMap<A, B, F>(
  next: (value: A) => Result<B, F>,
): <E>(result: Result<A, E>) => Result<B, E | F>;
/** Direct. */
export function flatMap<A, E, B, F>(
  result: Result<A, E>,
  next: (value: A) => Result<B, F>,
): Result<B, E | F>;
export function flatMap<A, E, B, F>(
  ...args:
    [(value: A) => Result<B, F>] | [Result<A, E>, (value: A) => Result<B, F>]
) {
  if (args.length === 2) return flatMapWith(...args);
  const [next] = args;
  return <D>(result: Result<A, D>) => flatMapWith(result, next);
}

/** Piped. */
export function mapError<E, const F>(
  change: (error: E) => F,
): <A>(result: Result<A, E>) => Result<A, F>;
/** Direct. */
export function mapError<A, E, const F>(
  result: Result<A, E>,
  change: (error: E) => F,
): Result<A, F>;
export function mapError<A, E, F>(
  ...args: [(error: E) => F] | [Result<A, E>, (error: E) => F]
) {
  if (args.length === 2) return mapErrorWith(...args);
  const [change] = args;
  return <D>(result: Result<D, E>) => mapErrorWith(result, change);
}

/** Piped. */
export function fromOption<const E>(
  onNone: () => E,
): <A>(option: Option<A>) => Result<A, E>;
/** Direct. */
export function fromOption<A, const E>(
  option: Option<A>,
  onNone: () => E,
): Result<A, E>;
export function fromOption<A, E>(...args: [() => E] | [Option<A>, () => E]) {
  if (args.length === 2) return fromOptionWith(...args);
  const [onNone] = args;
  return <D>(option: Option<D>) => fromOptionWith(option, onNone);
}
