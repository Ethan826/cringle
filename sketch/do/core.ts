import type { TypeLambda } from "./hkt.ts";
import type { Functor } from "./type-classes.ts";

export type { Kind, TypeClass, TypeLambda, URI } from "./hkt.ts";
export type { Applicative, Functor, Monad } from "./type-classes.ts";
export * as Option from "./option.ts";
export * as Result from "./result.ts";

/** Replace a success and leave all other slots alone. */
export const replace =
  <F extends TypeLambda>(F: Functor<F>) =>
  <B>(b: B) =>
    F.map((_a: unknown) => b);
