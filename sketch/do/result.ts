import type { Option } from "./option.ts";
import type { TypeLambda } from "./hkt.ts";
import { apFrom, type Functor, type Monad } from "./type-classes.ts";
import { run, success } from "./stop.ts";

export type Failure<E> = {
  readonly _tag: "Failure";
  readonly error: E;
  [Symbol.iterator](): Generator<Failure<E>, never, unknown>;
};
type Success<A> = {
  readonly _tag: "Success";
  readonly value: A;
  [Symbol.iterator](): Generator<never, A, unknown>;
};
export type Result<A, E> = Failure<E> | Success<A>;
export interface Lambda extends TypeLambda {
  readonly type: Result<this["Target"], this["Out1"]>;
}

function* failed<E>(this: Failure<E>): Generator<Failure<E>, never, unknown> {
  yield this;
  throw Error("Cannot resume Failure");
}
export const fail = <const E>(error: E): Result<never, E> => ({
  _tag: "Failure",
  error,
  [Symbol.iterator]: failed,
});
export const succeed = <A>(value: A): Result<A, never> => ({
  _tag: "Success",
  value,
  [Symbol.iterator]: success,
});
export const flatMap =
  <A, B, E2>(f: (a: A) => Result<B, E2>) =>
  <E>(x: Result<A, E>): Result<B, E | E2> =>
    x._tag === "Failure" ? x : f(x.value);
export const map = <A, B>(f: (a: A) => B) => flatMap((a: A) => succeed(f(a)));
export const functor: Functor<Lambda> = { map };

/** Share the same operations with generic code that sequences steps. */
export const monad: Monad<Lambda> = {
  map,
  of: succeed,
  flatMap,
  ap: apFrom<Lambda>({ map, flatMap }),
};

export function gen<S extends Failure<unknown>, A>(
  body: () => Generator<S, A, unknown>,
): Result<A, S["error"]> {
  const step = run(body);
  return step.done ? succeed(step.value) : step.value;
}

export const fromOption =
  <E>(onNone: () => E) =>
  <A>(x: Option<A>): Result<A, E> =>
    x._tag === "None" ? fail(onNone()) : succeed(x.value);
