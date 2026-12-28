// Adapted from Hodos. See THIRD_PARTY_NOTICES.txt.
import type { Kind, TypeClass, TypeLambda } from "./hkt.ts";
import { pipe } from "./pipe.ts";

/** Change the target while keeping all other slots. */
export interface Functor<F extends TypeLambda> extends TypeClass<F> {
  readonly map: <A, B>(
    f: (a: A) => B,
  ) => <R, O, E>(fa: Kind<F, R, O, E, A>) => Kind<F, R, O, E, B>;
}

/** Apply a wrapped function to a wrapped argument, function first. */
export interface Applicative<F extends TypeLambda> extends Functor<F> {
  readonly of: <A>(value: A) => Kind<F, unknown, never, never, A>;
  readonly ap: <R, O, E, A>(
    argument: Kind<F, R, O, E, A>,
  ) => <S, P, D, B>(
    change: Kind<F, S, P, D, (value: A) => B>,
  ) => Kind<F, R & S, O | P, E | D, B>;
}

/** Sequence dependent steps. Both inputs are needed and either output can occur. */
export interface Monad<F extends TypeLambda> extends Applicative<F> {
  readonly flatMap: <A, R, O, E, B>(
    next: (a: A) => Kind<F, R, O, E, B>,
  ) => <S, P, D>(
    source: Kind<F, S, P, D, A>,
  ) => Kind<F, R & S, O | P, E | D, B>;
}

/** Derive ap from sequencing so a failed function takes precedence. */
export const apFrom =
  <F extends TypeLambda>({
    map,
    flatMap,
  }: Pick<Monad<F>, "map" | "flatMap">): Applicative<F>["ap"] =>
  <R, O, E, A>(argument: Kind<F, R, O, E, A>) =>
  <S, P, D, B>(change: Kind<F, S, P, D, (value: A) => B>) => {
    const apply = (fn: (a: A) => B) => pipe(argument, map(fn));
    return pipe(change, flatMap<(a: A) => B, R, O, E, B>(apply));
  };
