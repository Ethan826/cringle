// What a program can yield. This file alone builds these values and reads their
// tags. Other files use its constructors and predicates.
import type { None } from "../do/option.ts";
import type { Failure } from "../do/result.ts";

/** Reads something that may run the caller's code. If that throws, it is no. */
export const isTrue = (test: () => boolean): boolean => {
  try {
    return test();
  } catch {
    return false;
  }
};

/** Whether a value has this tag. A function may have one too. */
export const isTagged = <const T extends PropertyKey>(
  value: unknown,
  tag: T,
): value is { readonly _tag: T } =>
  (typeof value === "object" || typeof value === "function")
  && value !== null
  && isTrue(() => "_tag" in value && value._tag === tag);

// Stops end a program.

export type Stop = None | Failure<unknown>;

export const isNone = (signal: unknown): signal is None =>
  isTagged(signal, "None");
export const isFailure = (signal: unknown): signal is Failure<unknown> =>
  isTagged(signal, "Failure");
export const isStop = <S>(signal: S): signal is Extract<S, Stop> =>
  isNone(signal) || isFailure(signal);

// Requests ask a handler for an answer.

/**
 * The key identifies the operation in the types. At run time, its declaration
 * does, since two operations may have one key (rule 10).
 */
export interface Request<K extends string = string, In = unknown, Out = never> {
  readonly _tag: "Request";
  readonly key: K;
  /** Compared by identity. It is an error only for its stack trace. */
  readonly declaration: Error;
  readonly input: In;
  readonly resume: (answer: Out) => void;
}

export const request = <K extends string, In, Out>(
  key: K,
  declaration: Error,
  input: In,
  resume: (answer: Out) => void,
): Request<K, In, Out> => ({
  _tag: "Request",
  key,
  declaration,
  input,
  resume,
});

const isRequest = (signal: unknown): signal is Request =>
  isTagged(signal, "Request");
/** Whether a signal asks for the operation with this declaration. */
export const asksFor = (signal: unknown, declaration: Error): boolean =>
  isRequest(signal) && signal.declaration === declaration;

/** The error for a signal that no handler and no runner answers. */
export const unanswered = (signal: unknown): Error => {
  if (isReservation(signal)) return Error("No scope around the request");
  return isRequest(signal)
    ? Error(`No handler for a request: ${signal.key}`, {
        cause: signal.declaration,
      })
    : Error("No handler for a request");
};

// What the library supplies. Each has a tag of its own, as a stop has, so no
// operation of a program can be taken for it.

type Work = () => void;
type Wait = (signal: AbortSignal) => Promise<void>;

/** The program does synchronous work outside itself. */
export interface IO {
  readonly _tag: "IO";
  readonly work: Work;
}
/** The program waits for a promise. */
export interface Async {
  readonly _tag: "Async";
  readonly wait: Wait;
}
/** The program needs a scope, which hands over a way to register a release. */
export interface Reservation<Commit> {
  readonly _tag: "Reservation";
  readonly resume: (commit: Commit) => void;
}
export const io = (work: Work): IO => ({ _tag: "IO", work });
export const async = (wait: Wait): Async => ({ _tag: "Async", wait });
export const reservation = <Commit>(
  resume: (commit: Commit) => void,
): Reservation<Commit> => ({ _tag: "Reservation", resume });

export const isIO = (signal: unknown): signal is IO => isTagged(signal, "IO");
export const isAsync = (signal: unknown): signal is Async =>
  isTagged(signal, "Async");
export const isReservation = (signal: unknown): boolean =>
  isTagged(signal, "Reservation");

/** What cleanup may ask for. It may not stop (rule 3). */
export type Ask = Request | IO | Async | Reservation<never>;

// Markers are notes from the library to whoever runs or closes a program. They
// never appear in a program's list of effects.

/** A clause that ends is "answered", also if it threw. */
type Phase = "cleanup" | "cleaned" | "closed" | "answered";
/** An error with its place in the order in which errors were caught. */
export interface Caught {
  readonly error: unknown;
  readonly order: number;
}
let caughtSoFar = 0;
/** Numbers an error. Call it as soon as the error is caught. */
export const caught = (error: unknown): Caught => {
  caughtSoFar += 1;
  return { error, order: caughtSoFar };
};
/**
 * What is on its way out when a cleanup ends. If the run is
 * canceled there, the runner has to keep it, since nobody else will see it.
 */
export type Leaving =
  | {
      readonly _tag: "Thrown";
      readonly thrown: Caught;
      /** The library throws it here for the first time (F54). */
      readonly isNew?: boolean;
    }
  | {
      readonly _tag: "Spoiled";
      readonly failure: Error;
      readonly parts: readonly Caught[];
    };
export const thrown = (error: unknown): Leaving => ({
  _tag: "Thrown",
  thrown: caught(error),
});
/** An error that nobody has thrown yet, even if a block threw the same value. */
export const thrownAnew = (error: unknown): Leaving => ({
  _tag: "Thrown",
  thrown: caught(error),
  isNew: true,
});
/** A block succeeded, and `failure` is made of its cleanup errors. */
export const spoiled = (failure: Error, parts: readonly Caught[]): Leaving => ({
  _tag: "Spoiled",
  failure,
  parts,
});

/** More means that the sender is closing and has further steps to take. */
export type Marker = { readonly _tag: "Marker"; readonly more: boolean } & (
  | {
      readonly at: Phase;
      readonly leaving?: Leaving;
      readonly isOwnEnd?: boolean;
    }
  | {
      readonly at: "report";
      readonly caught: Caught;
      /** Reported where it is thrown, so its place is its own (F56). */
      readonly isNew: boolean;
    }
);

export const mark = (at: Phase, leaving?: Leaving): Marker => ({
  _tag: "Marker",
  more: false,
  at,
  ...(leaving && { leaving }),
});
/** The last marker of a block that ended by itself, so nobody closed it. */
export const markOwnEnd = (
  at: "cleaned" | "closed",
  leaving?: Leaving,
): Marker => ({
  _tag: "Marker",
  more: false,
  at,
  isOwnEnd: true,
  ...(leaving && { leaving }),
});
export const report = (found: Caught, isNew = false): Marker => ({
  _tag: "Marker",
  more: true,
  at: "report",
  caught: found,
  isNew,
});
/** Pass on a marker from a program that is being closed. */
export const withMore = (marker: Marker): Marker =>
  marker.at === "report"
    ? { ...marker, more: true }
    : { ...mark(marker.at, marker.leaving), more: true };
/** The same marker once somebody has reported the error that it had. */
export const withoutLeaving = (marker: Marker): Marker =>
  marker.at === "report" ? marker : mark(marker.at);
export const isMarker = (signal: unknown): signal is Marker =>
  isTagged(signal, "Marker");

type Report = Extract<Marker, { readonly at: "report" }>;
export const isReport = (signal: unknown): signal is Report =>
  isMarker(signal) && signal.at === "report";

/**
 * Whether a program is closing here. Nobody looks for an abort then. The errors
 * of the cleanup are reported one by one, and the last marker of the closer has
 * the error that it throws next, so none is lost (F53).
 */
export const isClosing = (signal: unknown): boolean =>
  isMarker(signal) && signal.more;

/** How a marker changes the number of cleanups in progress. */
export const cleanupChange = (signal: unknown): -1 | 0 | 1 => {
  if (!isMarker(signal)) return 0;
  if (signal.at === "cleanup") return 1;
  return signal.at === "cleaned" ? -1 : 0;
};
/**
 * The error that a block caught and throws again after this marker. The error of
 * a clause has no place yet. It gets one where a block first catches it.
 */
export const thrownAgain = (marker: Marker): Caught | undefined =>
  marker.at !== "report"
  && marker.at !== "answered"
  && marker.leaving?._tag === "Thrown"
    ? marker.leaving.thrown
    : undefined;
/** Whether this error has a new place, also if it had one before. */
export const isThrownAnew = (marker: Marker): boolean =>
  marker.at !== "report"
  && marker.leaving?._tag === "Thrown"
  && marker.leaving.isNew === true;
/** Reads what is on its way out at this signal. */
export const matchLeaving = <B>(
  signal: unknown,
  onThrown: (error: unknown) => B,
  onOther: (errors: readonly Caught[]) => B,
): B => {
  if (!isMarker(signal) || signal.at === "report") return onOther([]);
  const { leaving } = signal;
  if (!leaving) return onOther([]);
  return leaving._tag === "Thrown"
    ? onThrown(leaving.thrown.error)
    : onOther(leaving.parts);
};
/** Whether a block that nobody closed ends here, and nobody has said so yet. */
export const isOwnEnd = (marker: Marker): boolean =>
  marker.at !== "report" && marker.isOwnEnd === true && !marker.more;
/** The error that the sender of a marker throws next, if there is one. */
export const nextThrown = (marker: Marker): readonly Caught[] => {
  if (marker.at === "report" || !marker.leaving) return [];
  const { leaving } = marker;
  return [leaving._tag === "Thrown" ? leaving.thrown : caught(leaving.failure)];
};

// Whether the code that runs now is a plain finally of a closing program. The
// library closes a program by a call to return, which runs that code before it
// comes back. So this is true only during the call, and nothing else can run
// in between. Nobody looks for an abort there, and a marker would end the
// finally early, since the closer answers it with return (F47).
let isClosingNow = false;
const during = <A>(closing: boolean, work: () => A): A => {
  const before = isClosingNow;
  isClosingNow = closing;
  try {
    return work();
  } finally {
    isClosingNow = before;
  }
};
/** Closes a generator, or takes its next step in closing. */
export const whileClosing = <A>(work: () => A): A => during(true, work);
/** Takes a step of a run. A run inside a closing finally is not closing. */
export const whileRunning = <A>(work: () => A): A => during(false, work);
/** Whether a handler may stop at a checkpoint now. */
export const mayLook = (): boolean => !isClosingNow;
