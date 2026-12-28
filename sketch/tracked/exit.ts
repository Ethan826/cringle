// How a run ends. This file alone builds exits and reads their tags.
import { isTagged, type Stop } from "./signals.ts";

type Done<A> = { readonly _tag: "Done"; readonly value: A };
type Cancelled = { readonly _tag: "Cancelled"; readonly reason: unknown };
type Defect = { readonly _tag: "Defect"; readonly error: unknown };
export type Primary<A, S> = Done<A> | Extract<S, Stop> | Cancelled | Defect;
type CleanupFailed<A, S> = {
  readonly _tag: "CleanupFailed";
  readonly primary: Primary<A, S>;
  readonly errors: readonly unknown[];
};
export type Exit<A, S> = Primary<A, S> | CleanupFailed<A, S>;

export const done = <A>(value: A): Done<A> => ({ _tag: "Done", value });
export const cancelled = (reason: unknown): Cancelled => ({
  _tag: "Cancelled",
  reason,
});
export const defect = (error: unknown): Defect => ({ _tag: "Defect", error });
export const cleanupFailed = <A, S>(
  primary: Primary<A, S>,
  errors: readonly unknown[],
): CleanupFailed<A, S> => ({ _tag: "CleanupFailed", primary, errors });

export const isDone = <A, S>(exit: Exit<A, S>): exit is Done<A> =>
  isTagged(exit, "Done");
export const isDefect = (exit: unknown): exit is Defect =>
  isTagged(exit, "Defect");
export const isCleanupFailed = <A, S>(
  exit: Exit<A, S>,
): exit is CleanupFailed<A, S> => isTagged(exit, "CleanupFailed");

/** The exit of a run that also collected these cleanup errors. */
export const withErrors = <A, S>(
  primary: Primary<A, S>,
  errors: readonly unknown[],
): Exit<A, S> =>
  errors.length === 0 ? primary : cleanupFailed(primary, errors);
