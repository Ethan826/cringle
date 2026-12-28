// Recovery handles a stop and removes it from the list of effects. It closes
// the program, runs its cleanup and then continues with the replacement.
import type { None } from "../do/option.ts";
import type { Failure } from "../do/result.ts";
import { close } from "./exits.ts";
import { gen, type Program, type Steps } from "./program.ts";
import {
  cleanupChange,
  isTagged,
  isFailure,
  isMarker,
  isNone,
} from "./signals.ts";

type HasTag<T> = { readonly _tag: T };
type Tags<S> =
  S extends Failure<infer E> ? (E extends HasTag<infer T> ? T : never) : never;
type ErrorWith<S, T> =
  S extends Failure<infer E> ? Extract<E, HasTag<T>> : never;
type OtherErrors<E> = [E] extends [never] ? never : Failure<E>;
type WithoutTag<S, T> =
  S extends Failure<infer E> ? OtherErrors<Exclude<E, HasTag<T>>> : S;

// How the watched program ended. It returned, or a stop selected a recovery.
type Returned<A> = { readonly _tag: "Returned"; readonly value: A };
type Stopped<B, S> = {
  readonly _tag: "Stopped";
  readonly next: Program<B, S>;
};
const returned = <A>(value: A): Returned<A> => ({ _tag: "Returned", value });
const stopped = <B, S>(next: Program<B, S>): Stopped<B, S> => ({
  _tag: "Stopped",
  next,
});
const isReturned = <A, B, S>(
  ended: Returned<A> | Stopped<B, S> | undefined,
): ended is Returned<A> => isTagged(ended, "Returned");

const recover = <A, S, Rest, B, S2>(
  source: Program<A, S>,
  select: (signal: S) => Program<B, S2> | undefined,
  isRest: (signal: unknown) => signal is Rest,
): Program<A | B, Rest | S2> =>
  gen(function* () {
    const iterator = source[Symbol.iterator]();
    let ended: Returned<A> | Stopped<B, S2> | undefined;
    try {
      ended = yield* watch(iterator, select, isRest);
    } finally {
      if (!isReturned(ended))
        yield* close(iterator, signal => pass(signal, isRest));
    }
    return isReturned(ended) ? ended.value : yield* ended.next;
  });

function* pass<Rest>(
  signal: unknown,
  isRest: (signal: unknown) => signal is Rest,
): Steps<Rest, void> {
  if (!isRest(signal)) throw Error("Stop during cleanup", { cause: signal });
  yield signal;
}

// A stop during cleanup is not this block's exit, so it is passed on.
function* watch<A, S, Rest, B, S2>(
  iterator: Steps<S, A>,
  select: (signal: S) => Program<B, S2> | undefined,
  isRest: (signal: unknown) => signal is Rest,
): Steps<Rest, Returned<A> | Stopped<B, S2>> {
  let depth = 0;
  let step = iterator.next();
  while (!step.done) {
    const signal = step.value;
    let move = () => iterator.next();
    depth += cleanupChange(signal);
    const next = isMarker(signal) || depth > 0 ? undefined : select(signal);
    if (next) return stopped(next);
    try {
      if (isMarker(signal)) yield signal;
      else yield* pass(signal, isRest);
    } catch (error) {
      move = () => iterator.throw(error);
    }
    step = move();
  }
  return returned(step.value);
}

/** Recover from the failure whose error has this tag. */
export const catchTag =
  <S, const T extends Tags<S>, B, S2>(
    tag: T,
    next: (error: ErrorWith<S, T>) => Program<B, S2>,
  ) =>
  <A>(source: Program<A, S>): Program<A | B, WithoutTag<S, T> | S2> => {
    const matches = (error: unknown): error is ErrorWith<S, T> =>
      isTagged(error, tag);
    const isRest = (signal: unknown): signal is WithoutTag<S, T> =>
      !isFailure(signal) || !matches(signal.error);
    const select = (signal: S) =>
      isFailure(signal) && matches(signal.error)
        ? next(signal.error)
        : undefined;
    return recover(source, select, isRest);
  };

/** Recover from a missing value. */
export const catchNone =
  <B, S2>(next: () => Program<B, S2>) =>
  <A, S>(source: Program<A, S>): Program<A | B, Exclude<S, None> | S2> => {
    const isRest = (signal: unknown): signal is Exclude<S, None> =>
      !isNone(signal);
    const select = (signal: S) => (isNone(signal) ? next() : undefined);
    return recover(source, select, isRest);
  };
