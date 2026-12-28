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
import type { Single } from "./single.ts";

type HasTag<T> = { readonly _tag: T };
type Tags<S> =
  S extends Failure<infer E> ? (E extends HasTag<infer T> ? T : never) : never;
// An error whose own tag is a union may or may not match. The callback gets it
// with the tag that matched, and it stays in the list of effects.
type Matching<E, T> =
  E extends HasTag<infer Own> ? (T extends Own ? E & HasTag<T> : never) : never;
type ErrorWith<S, T> = S extends Failure<infer E> ? Matching<E, T> : never;
type OtherErrors<E> = [E] extends [never] ? never : Failure<E>;
type WithoutTag<S, T> =
  S extends Failure<infer E> ? OtherErrors<Exclude<E, HasTag<T>>> : S;

// How the watched program ended. It returned, or a stop was selected.
type Returned<A> = { readonly _tag: "Returned"; readonly value: A };
type Selected<X> = { readonly _tag: "Selected"; readonly stop: X };
type Ended<A, X> = Returned<A> | Selected<X>;
const returned = <A>(value: A): Returned<A> => ({ _tag: "Returned", value });
const selected = <X>(stop: X): Selected<X> => ({ _tag: "Selected", stop });
const isReturned = <A, X>(
  ended: Ended<A, X> | undefined,
): ended is Returned<A> => isTagged(ended, "Returned");

/** Splits signals into the stops to recover from and the rest. */
interface Split<X, Rest> {
  readonly isSelected: (signal: unknown) => signal is X;
  readonly isRest: (signal: unknown) => signal is Rest;
}

// The callback runs last, after the stopped program has closed and cleaned up.
const recover = <A, S, X, Rest, B, S2>(
  source: Program<A, S>,
  split: Split<X, Rest>,
  next: (stop: X) => Program<B, S2>,
): Program<A | B, Rest | S2> =>
  gen(function* () {
    const iterator = source[Symbol.iterator]();
    let ended: Ended<A, X> | undefined;
    try {
      ended = yield* watch(iterator, split);
    } finally {
      if (!isReturned(ended))
        yield* close(iterator, signal => pass(signal, split.isRest));
    }
    return isReturned(ended) ? ended.value : yield* next(ended.stop);
  });

function* pass<Rest>(
  signal: unknown,
  isRest: (signal: unknown) => signal is Rest,
): Steps<Rest, void> {
  if (!isRest(signal)) throw Error("Stop during cleanup", { cause: signal });
  yield signal;
}

// A stop during cleanup is not this block's exit, so it is passed on.
function* watch<A, S, X, Rest>(
  iterator: Steps<S, A>,
  { isSelected, isRest }: Split<X, Rest>,
): Steps<Rest, Ended<A, X>> {
  let depth = 0;
  let step = iterator.next();
  while (!step.done) {
    const signal = step.value;
    let move = () => iterator.next();
    depth += cleanupChange(signal);
    if (depth === 0 && isSelected(signal)) return selected(signal);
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

/** Recover from the failure whose error has this one tag. */
export const catchTag =
  <S, const T extends Tags<S>, B, S2>(
    tag: T & Single<T>,
    next: (error: ErrorWith<S, T>) => Program<B, S2>,
  ) =>
  <A>(source: Program<A, S>): Program<A | B, WithoutTag<S, T> | S2> => {
    const isSelected = (signal: unknown): signal is Failure<ErrorWith<S, T>> =>
      isFailure(signal) && isTagged(signal.error, tag);
    const isRest = (signal: unknown): signal is WithoutTag<S, T> =>
      !isSelected(signal);
    return recover(source, { isSelected, isRest }, stop => next(stop.error));
  };

/** Recover from a missing value. */
export const catchNone =
  <B, S2>(next: () => Program<B, S2>) =>
  <A, S>(source: Program<A, S>): Program<A | B, Exclude<S, None> | S2> => {
    const isRest = (signal: unknown): signal is Exclude<S, None> =>
      !isNone(signal);
    return recover(source, { isSelected: isNone, isRest }, next);
  };
