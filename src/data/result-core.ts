/**
 * The successful case of a result, holding `value`. A result that `succeed`
 * returns is frozen, but the value inside it is left as it was given.
 */
type Success<A> = { readonly _tag: "Success"; readonly value: A };

/**
 * The failed case of a result, holding the reason in `error`. A result that
 * `fail` returns is frozen, but the error inside it is left as it was given.
 */
type Failure<E> = { readonly _tag: "Failure"; readonly error: E };

/**
 * A success with a value of type `A`, or a failure with an error of type
 * `E`. Make one with `succeed`, `fail` or `fromOption`, and read it with
 * `isSuccess`, `isFailure` or `match`. Any value can be inside either case,
 * including `undefined`, an `Error`, an option and another result.
 *
 * A union of results is the type that TypeScript gives an expression that
 * can make more than one kind of result. A function that returns
 * `fail({ _tag: "Low" })` in one branch, `fail({ _tag: "High", max: 9 })`
 * in another and `succeed(n)` in the last, with no annotation, has the type
 * `Result<never, Low> | Result<never, High> | Result<number, never>`. Here
 * `Low` and `High` stand for the types of the two errors. The functions here
 * accept such a union and treat it as
 * `Result<number, Low | High>`.
 */
export type Result<A, E> = Success<A> | Failure<E>;

/**
 * The type that every result fits, a union of results too. A function that
 * takes the whole type of a result as `R extends AnyResult` reads its value
 * and error types with `ValueOf` and `ErrorOf`.
 */
export type AnyResult = Result<unknown, unknown>;

/**
 * The value type of a result: the union of the value types of every success
 * in `R`. It is `never` when `R` has no success, as for `fail(error)`. A
 * `value` field counts only where the tag of its member can be `"Success"`.
 */
export type ValueOf<R> = R extends {
  readonly _tag: infer T;
  readonly value: infer A;
}
  ? "Success" extends T
    ? A
    : T extends "Success"
      ? A
      : never
  : never;

/**
 * The error type of a result: the union of the error types of every failure
 * in `R`. It is `never` when `R` has no failure, as for `succeed(value)`. An
 * `error` field counts only where the tag of its member can be `"Failure"`.
 */
export type ErrorOf<R> = R extends {
  readonly _tag: infer T;
  readonly error: infer E;
}
  ? "Failure" extends T
    ? E
    : T extends "Failure"
      ? E
      : never
  : never;

/** The types that a literal can have. */
export type Literal =
  string | number | boolean | bigint | symbol | null | undefined;

/**
 * Every type fits it. As the bound of the error type, with `L` the literals,
 * it makes TypeScript keep the literal types of an error written in the
 * call, at any depth, without making its fields or lists readonly.
 */
export type Exact<L> =
  L | { [key: string | symbol]: Exact<L> } | {} | null | undefined;

/**
 * A success that holds `value`, whatever it is: `undefined`, `null`, `NaN`,
 * a function, an option or another result are kept as given. Its error type
 * is `never`, so it fits a result with any error. The result is frozen one
 * level deep, so an object inside it stays writable. A literal widens, so
 * `succeed(1)` has the type `Result<number, never>`.
 */
export const succeed = <A>(value: A): Result<A, never> =>
  Object.freeze({ _tag: "Success", value });

/**
 * A failure that holds `error`, whatever it is, as the same object. The error
 * keeps its exact type: `fail("BadCount")` has the error type `"BadCount"`.
 * An object written in the call keeps the literal types of its fields, at
 * any depth. Its fields and lists stay writable in the type, so
 * `issues: ["negative"]` fits `string[]`. A value that already has a type
 * keeps it: a `string` stays `string`, a readonly type stays readonly and a
 * class instance keeps its class. The result is frozen one level deep, so an
 * object inside it stays writable.
 *
 * Two error classes with the same shape become one type inside a result,
 * because TypeScript compares objects by their shape. Give each class a
 * `_tag` of its own to keep them apart.
 */
export const fail = <E extends Exact<L>, L extends Literal = Literal>(
  error: E,
): Result<never, E> => Object.freeze({ _tag: "Failure", error });

/**
 * True for a success, also when its value is falsy, and narrows the result
 * so that `value` can be read. It takes a union of results too, and narrows
 * it in both branches, so `value` has the union of their value types.
 */
export const isSuccess = <R extends AnyResult>(
  result: R,
): result is R & Success<ValueOf<R>> => result._tag === "Success";

/**
 * True for a failure, also when its error is falsy, and narrows the result
 * so that `error` can be read. It takes a union of results too, and narrows
 * it in both branches, so `error` has the union of their error types.
 */
export const isFailure = <R extends AnyResult>(
  result: R,
): result is R & Failure<ErrorOf<R>> => result._tag === "Failure";
