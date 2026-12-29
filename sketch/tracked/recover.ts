// Recovery handles a stop and removes it from the list of effects. It closes
// the program, runs its cleanup and then continues with the replacement.
import type { None } from "../do/option.ts";
import type { Failure } from "../do/result.ts";
import { close, drive, forward, watched, type Source } from "./exits.ts";
import { gen, type Program, type Steps } from "./program.ts";
import {
  cleanupChange,
  isTagged,
  isFailure,
  isMarker,
  isNone,
  isStop,
  mark,
  markOwnEnd,
  thrownAnew,
} from "./signals.ts";
import type { Single } from "./single.ts";

type HasTag<T> = { readonly _tag: T };
type ErrorsOf<S> = S extends Failure<infer E> ? E : never;
type Tags<S> = ErrorsOf<S> extends HasTag<infer T> ? T : never;

// The text of a tag. An enum member and a literal with the same text are
// different types and the same value.
type TextOf<Tag> = Tag extends string ? `${Tag}` : never;
type IsTag<E, T> =
  E extends HasTag<infer Own>
    ? [TextOf<Own>] extends [TextOf<T>]
      ? true
      : false
    : false;
type ErrorWith<E, T> = E extends unknown
  ? IsTag<E, T> extends true
    ? E
    : never
  : never;
type OtherErrors<E, T> = Exclude<E, ErrorWith<E, T>>;
type FailureOf<E> = [E] extends [never] ? never : Failure<E>;
type WithoutTag<S, T> =
  S extends Failure<infer E> ? FailureOf<OtherErrors<E, T>> : S;

// A value may have fields that its type does not show. So a tag tells errors
// apart only if every error in the list has a tag that is one literal.
type LacksTag<E> =
  E extends HasTag<infer Own>
    ? [Single<Own>] extends [never]
      ? E
      : [Own] extends [string]
        ? never
        : E
    : E;
type IfAllTagged<E> = [LacksTag<E>] extends [never] ? unknown : never;

/** Reads the tag of an error. That may run the program's code and throw. */
const hasTag = (error: unknown, tag: string): boolean =>
  (typeof error === "object" || typeof error === "function")
  && error !== null
  && "_tag" in error
  && error._tag === tag;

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
    const watching = watched(iterator);
    let ended: Ended<A, X> | undefined;
    let failed: { readonly error: unknown } | undefined;
    try {
      ended = yield* watch(watching, split);
    } catch (error) {
      failed = { error };
      throw error;
    } finally {
      const reply = (signal: S) => passInCleanup(signal, split.isRest);
      // The error of a tag is thrown after the cleanup, so it gets its place
      // only then (F52). Without a stop or an error, somebody else is closing
      // this program.
      const last = () => {
        if (failed) return markOwnEnd("closed", thrownAnew(failed.error));
        return ended ? markOwnEnd("closed") : mark("closed");
      };
      if (watching.isLive()) yield* close(iterator, reply, last);
    }
    if (isReturned(ended)) return ended.value;
    // Under drive, an error that it throws while it closes cannot wake a caller.
    return yield* drive(next(ended.stop)[Symbol.iterator](), forward);
  });

// A tag may change when it is read again, so a stop that was not selected
// before may look selected here. It must not be dropped.
const checked = <Rest>(
  signal: unknown,
  isRest: (signal: unknown) => signal is Rest,
): Rest => {
  if (isRest(signal)) return signal;
  throw Error("The tag of a stop changed", { cause: signal });
};

// In cleanup every stop is an error, whichever stops this block recovers from.
// So nobody asks for its tag, which may run the program's code (F45).
function* passInCleanup<Rest>(
  signal: unknown,
  isRest: (signal: unknown) => signal is Rest,
): Steps<Rest, void> {
  if (isStop(signal)) throw Error("Stop during cleanup", { cause: signal });
  yield checked(signal, isRest);
}

// A stop during cleanup is not this block's exit, so it is passed on.
function* watch<A, S, X, Rest>(
  source: Source<S, A>,
  { isSelected, isRest }: Split<X, Rest>,
): Steps<Rest, Ended<A, X>> {
  let depth = 0;
  let step = source.next();
  while (!step.done) {
    const signal = step.value;
    let move = source.next;
    depth += cleanupChange(signal);
    if (depth === 0 && isSelected(signal)) return selected(signal);
    // This may read the tag again. If that throws, the error leaves from here,
    // so no catch in the program sees it (F55).
    const isOutside = depth === 0 && !isMarker(signal);
    const outside = isOutside ? [checked(signal, isRest)] : [];
    try {
      if (isMarker(signal)) yield signal;
      else if (depth > 0) yield* passInCleanup(signal, isRest);
      for (const passed of outside) yield passed;
    } catch (error) {
      move = () => source.throw(error);
    }
    step = move();
  }
  return returned(step.value);
}

/**
 * Recover from the failure whose error has this one tag. It compiles only if
 * every error of the program has a tag. If a tag cannot be read, that error is
 * thrown after cleanup, since nobody can say whether it matches.
 */
export const catchTag =
  <S, const T extends Tags<S>, B, S2>(
    tag: T & string & Single<T> & IfAllTagged<ErrorsOf<S>>,
    next: (error: ErrorWith<ErrorsOf<S>, T>) => Program<B, S2>,
  ) =>
  <A>(source: Program<A, S>): Program<A | B, WithoutTag<S, T> | S2> => {
    type Stop = Failure<ErrorWith<ErrorsOf<S>, T>>;
    const isSelected = (signal: unknown): signal is Stop =>
      isFailure(signal) && hasTag(signal.error, tag);
    const isRest = (signal: unknown): signal is WithoutTag<S, T> =>
      !isSelected(signal);
    return recover(source, { isSelected, isRest }, stop => next(stop.error));
  };

const catch_ =
  <S, B, S2>(next: (error: ErrorsOf<S>) => Program<B, S2>) =>
  <A>(
    source: Program<A, S>,
  ): Program<A | B, Exclude<S, Failure<unknown>> | S2> => {
    const isSelected = (signal: unknown): signal is Failure<ErrorsOf<S>> =>
      isFailure(signal);
    const isRest = (signal: unknown): signal is Exclude<S, Failure<unknown>> =>
      !isFailure(signal);
    return recover(source, { isSelected, isRest }, stop => next(stop.error));
  };
/** Recover from every failure, whether or not its error has a tag. */
export { catch_ as catch };

/** Recover from a missing value. */
export const catchNone =
  <B, S2>(next: () => Program<B, S2>) =>
  <A, S>(source: Program<A, S>): Program<A | B, Exclude<S, None> | S2> => {
    const isRest = (signal: unknown): signal is Exclude<S, None> =>
      !isNone(signal);
    return recover(source, { isSelected: isNone, isRest }, next);
  };
