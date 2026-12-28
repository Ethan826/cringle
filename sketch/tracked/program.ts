// A prototype for docs/design.md. Every effect a program can have is listed in
// its type, including stops, IO, waits and open scopes.
import type { TypeLambda } from "../do/hkt.ts";
import { apFrom, type Monad } from "../do/type-classes.ts";
import type { Marker } from "./signals.ts";

export type Steps<S, A> = Generator<S | Marker, A, unknown>;

/** Work that has not started. S lists the effects still to be handled. */
export interface Program<A, S> {
  [Symbol.iterator](): Steps<S, A>;
}

export const gen = <S = never, A = never>(
  body: () => Steps<S, A>,
): Program<A, S> => ({ [Symbol.iterator]: body });

/** A function that returns a program. Name the generator for stack traces. */
export const fn =
  <Args extends readonly unknown[], S = never, A = never>(
    body: (...args: Args) => Steps<S, A>,
  ) =>
  (...args: Args): Program<A, S> =>
    gen(() => body(...args));

export const succeed = <A>(value: A): Program<A, never> =>
  gen(function* () {
    return value;
  });

export const flatMap =
  <A, B, S2>(next: (value: A) => Program<B, S2>) =>
  <S>(source: Program<A, S>): Program<B, S | S2> =>
    gen(function* () {
      const value = yield* source;
      return yield* next(value);
    });

export const map = <A, B>(change: (value: A) => B) =>
  flatMap((value: A) => succeed(change(value)));

export interface Lambda extends TypeLambda {
  readonly type: Program<this["Target"], this["Out1"]>;
}

/** Lets a function written for any Monad work on programs. */
export const monad: Monad<Lambda> = {
  map,
  of: succeed,
  flatMap,
  ap: apFrom<Lambda>({ map, flatMap }),
};
