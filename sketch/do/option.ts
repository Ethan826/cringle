import type { TypeLambda } from "./hkt.ts";
import { apFrom, type Functor, type Monad } from "./type-classes.ts";
import { run, success } from "./stop.ts";

export type None = {
  readonly _tag: "None";
  [Symbol.iterator](): Generator<None, never, unknown>;
};
type Some<A> = {
  readonly _tag: "Some";
  readonly value: A;
  [Symbol.iterator](): Generator<never, A, unknown>;
};
export type Option<A> = None | Some<A>;
export interface Lambda extends TypeLambda {
  readonly type: Option<this["Target"]>;
}

const missing: None = {
  _tag: "None",
  *[Symbol.iterator]() {
    yield this;
    throw Error("Cannot resume None");
  },
};
export const none = (): Option<never> => missing;
export const some = <A>(value: A): Option<A> => ({
  _tag: "Some",
  value,
  [Symbol.iterator]: success,
});
export const flatMap =
  <A, B>(f: (a: A) => Option<B>) =>
  (x: Option<A>): Option<B> =>
    x._tag === "None" ? x : f(x.value);
export const map = <A, B>(f: (a: A) => B) => flatMap((a: A) => some(f(a)));
export const functor: Functor<Lambda> = { map };

/** Share the same operations with generic code that sequences steps. */
export const monad: Monad<Lambda> = {
  map,
  of: some,
  flatMap,
  ap: apFrom<Lambda>({ map, flatMap }),
};

export function gen<A>(body: () => Generator<None, A, unknown>): Option<A> {
  const step = run(body);
  return step.done ? some(step.value) : step.value;
}
