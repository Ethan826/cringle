import {
  cancelled,
  defect,
  done,
  isDone,
  withErrors,
  type Exit,
  type Primary,
} from "./exit.ts";
import { close, watched, type Source } from "./exits.ts";
import type { Program, Steps } from "./program.ts";
import {
  cleanupChange,
  isAsync,
  isClosing,
  isIO,
  isMarker,
  isReport,
  isStop,
  isThrownAnew,
  isTrue,
  matchLeaving,
  thrownAgain,
  unanswered,
  whileRunning,
  type Async,
  type Caught,
  type IO,
  type Stop,
} from "./signals.ts";

type Host = IO | Async;
/** Work for the host, and whether cancellation should reach it. */
type Need = { readonly request: Host; readonly shielded: boolean };

// The error may be anything, and reading it can run its own code.
const isAbortOf = (error: unknown, reason: unknown): boolean =>
  Object.is(error, reason)
  || isTrue(
    () =>
      error instanceof Error
      && error.name === "AbortError"
      && Object.is(error.cause, reason),
  );

// A block that throws an error again says so first, with the number that it
// gave the error. A block around it gives the same error a later number. The
// first one is its place in the exit. Each cleanup has its own places, since
// another cleanup may throw the same value anew.
type Places = Map<unknown, number>;
const remember = (places: Places, { error, order }: Caught): void => {
  if (!places.has(error)) places.set(error, order);
};
const takeFrom =
  (places: Places | undefined) =>
  ({ error, order }: Caught): Caught => {
    const first = places?.get(error) ?? order;
    places?.delete(error);
    return { error, order: first };
  };

// Decides everything about a run except how the host does its work. The
// runners below share it, so they agree on exits, cleanup and errors.
function* interpret<A, S>(
  program: Program<A, S>,
  signal?: AbortSignal,
): Generator<Need, Exit<A, S>, void> {
  const errors: Caught[] = [];
  let cleaning = 0;
  const reason = (): unknown => signal?.reason;

  // The program may throw the abort reason itself, in any place.
  const exitFor = (error: unknown) =>
    signal?.aborted && isAbortOf(error, reason())
      ? cancelled(reason())
      : defect(error);

  function* pump<B>(
    source: Source<S, B>,
    closing: boolean,
  ): Generator<Need, Primary<B, S>, void> {
    const isFree = () => !closing && cleaning === 0;
    const isAborted = () => isFree() && signal?.aborted === true;
    // The places of each cleanup that is open, from the outside in.
    const open: Places[] = [];
    let step = whileRunning(source.next);
    while (!step.done) {
      const request = step.value;
      let move = source.next;
      let places = open.at(-1);
      if (isMarker(request)) {
        const change = cleanupChange(request);
        cleaning += change;
        if (change > 0) open.push(new Map());
        if (change < 0) places = open.pop();
        const around = open.at(-1);
        const again = thrownAgain(request);
        if (again && isThrownAnew(request)) around?.delete(again.error);
        if (again && around) remember(around, again);
        if (isReport(request)) {
          const { caught, isNew } = request;
          errors.push(isNew ? caught : takeFrom(places)(caught));
        }
      } else if (isStop(request)) {
        if (cleaning === 0) return request;
        const cause = request;
        move = () => source.throw(Error("Stop during cleanup", { cause }));
      } else if (isIO(request) || isAsync(request)) {
        if (isAborted()) return cancelled(reason());
        try {
          yield { request, shielded: !isFree() };
        } catch (error) {
          // After an abort the program stops here. An unrelated error stays
          // visible as the defect.
          if (isAborted()) return exitFor(error);
          // A step throws anew, also if it throws a value that was thrown before.
          places?.delete(error);
          move = () => source.throw(error);
        }
      } else {
        const error = unanswered(request);
        // The types allow this if two operations have one key. No catch in the
        // program may hide it, except in the library's cleanup (rule 10).
        if (isFree()) return isAborted() ? cancelled(reason()) : defect(error);
        move = () => source.throw(error);
      }
      if (isAborted() && !isClosing(request))
        return matchLeaving(
          request,
          (error): Primary<B, S> => exitFor(error),
          found => {
            errors.push(...found.map(takeFrom(places)));
            return cancelled(reason());
          },
        );
      step = whileRunning(move);
    }
    return done(step.value);
  }

  if (signal?.aborted) return cancelled(signal.reason);
  const iterator = program[Symbol.iterator]();
  const source = watched(iterator);
  let primary: Primary<A, S>;
  try {
    primary = yield* pump(source, false);
  } catch (error) {
    primary = exitFor(error);
  }
  // Ask the program itself whether it still has to close. An error does not
  // tell, since it may have come from this function.
  if (source.isLive()) yield* pump(watched(close(iterator, pass)), true);
  const inOrder = errors.toSorted((one, next) => one.order - next.order);
  return withErrors(
    primary,
    inOrder.map(({ error }) => error),
  );
}

function* pass<S>(signal: S): Steps<S, void> {
  yield signal;
}

function finish<A, S>(program: Program<A, S>): Exit<A, S> {
  const machine = interpret(program);
  let step = machine.next();
  while (!step.done) {
    const { request } = step.value;
    try {
      if (!isIO(request)) throw Error("This runner cannot wait");
      request.work();
    } catch (error) {
      step = machine.throw(error);
      continue;
    }
    step = machine.next();
  }
  return step.value;
}

/** Run a program with no effects left except stops. */
export const run = <A, S extends Stop>(program: Program<A, S>): Exit<A, S> =>
  finish(program);

/** Run a program that may also do IO. */
export const runSyncExit = <A, S extends Stop | IO>(
  program: Program<A, S>,
): Exit<A, S> => finish(program);

/** Run a program that may also do IO and wait. */
export const runPromiseExit = async <A, S extends Stop | IO | Async>(
  program: Program<A, S>,
  signal: AbortSignal = new AbortController().signal,
): Promise<Exit<A, S>> => {
  const shield = new AbortController().signal;
  const machine = interpret(program, signal);
  let step = machine.next();
  while (!step.done) {
    const { request, shielded } = step.value;
    try {
      if (isIO(request)) request.work();
      else await request.wait(shielded ? shield : signal);
    } catch (error) {
      step = machine.throw(error);
      continue;
    }
    step = machine.next();
  }
  return step.value;
};
