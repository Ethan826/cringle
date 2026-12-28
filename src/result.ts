import { isSome, type Option } from "./option.ts";
import {
  type AnyResult,
  type ErrorOf,
  fail,
  isSuccess,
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
export { flatMap, map, mapError } from "./result-map.ts";

/**
 * The type of the value in an option: the union of the value types of every
 * present option in `O`. It is `never` for an option that is always absent.
 */
type PresentValueOf<O> = O extends { readonly value: infer A } ? A : never;

/**
 * The two cases that `match` chooses between. `onFailure` takes the error
 * and `onSuccess` takes the value. Their results may differ in type.
 */
type Cases<A, E, B, C> = {
  readonly onFailure: (error: E) => B;
  readonly onSuccess: (value: A) => C;
};

/**
 * `match` with both arguments. Reads and calls only the case that applies,
 * once, so the other case is never read.
 */
const matchWith = <A, E, B, C>(
  result: Result<A, E>,
  cases: Cases<A, E, B, C>,
): B | C =>
  isSuccess(result)
    ? cases.onSuccess(result.value)
    : cases.onFailure(result.error);

/** `fromOption` with both arguments. Calls `onNone` only when absent. */
const fromOptionWith = <A, E>(
  option: Option<A>,
  onNone: () => E,
): Result<A, E> => (isSome(option) ? succeed(option.value) : fail(onNone()));

/**
 * Takes the cases and returns a function that matches a result, for use in
 * a pipe, where TypeScript infers the inputs of the cases from the result.
 * Making that function reads and calls neither case.
 */
export function match<R extends AnyResult, B, C = B>(
  cases: Cases<ValueOf<R>, ErrorOf<R>, B, C>,
): (result: R) => B | C;
/**
 * Takes cases whose inputs have written types, and returns a function that
 * matches a result with that value and error type. Making that function
 * reads and calls neither case.
 */
export function match<A, E, B, C = B>(
  cases: Cases<A, E, B, C>,
): (result: Result<A, E>) => B | C;
/**
 * Calls `onSuccess` with the value of a success, or `onFailure` with the
 * error of a failure, and returns its result unchanged. The other case is
 * neither read nor called, and an error that a case throws passes through
 * as it is. A union of results is accepted, and the cases take the union of
 * its value types and of its error types.
 */
export function match<R extends AnyResult, B, C = B>(
  result: R,
  cases: Cases<ValueOf<R>, ErrorOf<R>, B, C>,
): B | C;
export function match<A, E, B, C>(
  ...args: [Cases<A, E, B, C>] | [Result<A, E>, Cases<A, E, B, C>]
) {
  if (args.length === 2) return matchWith(...args);
  const [cases] = args;
  return (result: Result<A, E>) => matchWith(result, cases);
}

/**
 * Takes `onNone` and returns a function that turns an option of any type
 * into a result, for use in a pipe. The error keeps its exact type, as in
 * `fail`. Making that function calls nothing.
 */
export function fromOption<const E>(
  onNone: () => E,
): <O extends Option<unknown>>(option: O) => Result<PresentValueOf<O>, E>;
/**
 * A success holding the value of a present option, whatever it is, even
 * `undefined`. For an absent option, a failure holding what `onNone`
 * returns, as the same object. `onNone` runs once, with no argument, and
 * only for an absent option. The error keeps its exact type, as in `fail`.
 * An error that `onNone` throws passes through as it is. A union of options
 * is accepted, and the value type is the union of their value types.
 */
export function fromOption<O extends Option<unknown>, const E>(
  option: O,
  onNone: () => E,
): Result<PresentValueOf<O>, E>;
export function fromOption<A, E>(...args: [() => E] | [Option<A>, () => E]) {
  if (args.length === 2) return fromOptionWith(...args);
  const [onNone] = args;
  return <D>(option: Option<D>) => fromOptionWith(option, onNone);
}
