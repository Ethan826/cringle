// What a program can yield. This file alone builds these values and reads their
// tags. Other files use its constructors and predicates.
import type { None } from "../do/option.ts";
import type { Failure } from "../do/result.ts";

/** Whether a value is an object with this tag. */
export const isTagged = <const T extends string>(
  value: unknown,
  tag: T,
): value is { readonly _tag: T } =>
  typeof value === "object"
  && value !== null
  && "_tag" in value
  && value._tag === tag;

// Stops end a program.

export type Stop = None | Failure<unknown>;

export const isNone = (signal: unknown): signal is None =>
  isTagged(signal, "None");
export const isFailure = (signal: unknown): signal is Failure<unknown> =>
  isTagged(signal, "Failure");
export const isStop = <S>(signal: S): signal is Extract<S, Stop> =>
  isNone(signal) || isFailure(signal);

// Requests ask a handler for an answer.

/** The key identifies the operation. The name is for people to read. */
export interface Request<K extends symbol = symbol, In = unknown, Out = never> {
  readonly _tag: "Request";
  readonly key: K;
  readonly name: string;
  readonly input: In;
  readonly resume: (answer: Out) => void;
}

export const request = <K extends symbol, In, Out>(
  key: K,
  name: string,
  input: In,
  resume: (answer: Out) => void,
): Request<K, In, Out> => ({ _tag: "Request", key, name, input, resume });

const isRequest = (signal: unknown): signal is Request =>
  isTagged(signal, "Request");
/** Whether a signal asks for the operation with this key. */
export const asksFor = (signal: unknown, key: symbol): boolean =>
  isRequest(signal) && signal.key === key;

// Markers are notes from the library to whoever runs or closes a program. They
// never appear in a program's list of effects.

type Phase = "cleanup" | "cleaned" | "mask" | "unmask" | "closed";
/**
 * What is on its way out when a cleanup or an open ends. If the run is
 * canceled there, the runner has to keep it, since nobody else will see it.
 */
export type Leaving =
  | { readonly _tag: "Thrown"; readonly error: unknown }
  | { readonly _tag: "Spoiled"; readonly errors: readonly unknown[] };
export const thrown = (error: unknown): Leaving => ({ _tag: "Thrown", error });
export const spoiled = (errors: readonly unknown[]): Leaving => ({
  _tag: "Spoiled",
  errors,
});

/** More means that the sender is closing and has further steps to take. */
export type Marker = { readonly _tag: "Marker"; readonly more: boolean } & (
  | { readonly at: Phase; readonly leaving?: Leaving }
  | { readonly at: "report"; readonly error: unknown }
);

export const mark = (at: Phase, leaving?: Leaving): Marker => ({
  _tag: "Marker",
  more: false,
  at,
  ...(leaving && { leaving }),
});
export const report = (error: unknown): Marker => ({
  _tag: "Marker",
  more: true,
  at: "report",
  error,
});
/** Pass on a marker from a program that is being closed. */
export const withMore = (marker: Marker): Marker => ({ ...marker, more: true });
export const isMarker = (signal: unknown): signal is Marker =>
  isTagged(signal, "Marker");

type Report = Extract<Marker, { readonly at: "report" }>;
export const isReport = (signal: unknown): signal is Report =>
  isMarker(signal) && signal.at === "report";

/** How a marker changes the number of cleanups in progress. */
export const cleanupChange = (signal: unknown): -1 | 0 | 1 => {
  if (!isMarker(signal)) return 0;
  if (signal.at === "cleanup") return 1;
  return signal.at === "cleaned" ? -1 : 0;
};
/** Reads what is on its way out at this signal. */
export const matchLeaving = <B>(
  signal: unknown,
  onThrown: (error: unknown) => B,
  onOther: (errors: readonly unknown[]) => B,
): B => {
  if (!isMarker(signal) || signal.at === "report" || !signal.leaving)
    return onOther([]);
  const { leaving } = signal;
  return leaving._tag === "Thrown"
    ? onThrown(leaving.error)
    : onOther(leaving.errors);
};

/** Whether an acquisition has just ended, with or without a resource. */
export const isUnmask = (signal: unknown): boolean =>
  isMarker(signal) && signal.at === "unmask";

/** How a marker changes the number of blocks that hold off cancellation. */
export const maskChange = (signal: unknown): -1 | 0 | 1 => {
  if (!isMarker(signal)) return 0;
  if (signal.at === "mask") return 1;
  return signal.at === "unmask" ? -1 : 0;
};
