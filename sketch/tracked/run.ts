import { isAsync, isIO, type Async, type IO } from "./effects.ts";
import {
  cancelled,
  defect,
  done,
  isDone,
  withErrors,
  type Exit,
  type Primary,
} from "./exit.ts";
import { close } from "./exits.ts";
import type { Program, Steps } from "./program.ts";
import {
  cleanupChange,
  isMarker,
  isReport,
  isStop,
  isTrue,
  matchLeaving,
  type Marker,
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

// Decides everything about a run except how the host does its work. The
// runners below share it, so they agree on exits, cleanup and errors.
function* interpret<A, S>(
  program: Program<A, S>,
  signal?: AbortSignal,
): Generator<Need, Exit<A, S>, void> {
  const errors: unknown[] = [];
  let cleaning = 0;
  const reason = (): unknown => signal?.reason;

  function* pump<B>(
    source: Source<S, B>,
    closing: boolean,
  ): Generator<Need, Primary<B, S>, void> {
    const isFree = () => !closing && cleaning === 0;
    const isAborted = () => isFree() && signal?.aborted === true;
    let step = source.next();
    while (!step.done) {
      const request = step.value;
      let move = source.next;
      if (isMarker(request)) {
        cleaning += cleanupChange(request);
        if (isReport(request)) errors.push(request.error);
      } else if (isStop(request)) {
        if (cleaning === 0) return request;
        const cause = request;
        move = () => source.throw(Error("Stop during cleanup", { cause }));
      } else if (isIO(request) || isAsync(request)) {
        if (isAborted()) return cancelled(reason());
        try {
          yield { request, shielded: !isFree() };
          request.resume();
        } catch (error) {
          // After an abort the program stops here. An unrelated error stays
          // visible as the defect.
          if (isAborted())
            return isAbortOf(error, reason())
              ? cancelled(reason())
              : defect(error);
          move = () => source.throw(error);
        }
      } else move = () => source.throw(Error("No handler for a request"));
      if (isAborted() && !isReport(request))
        return matchLeaving(
          request,
          (error): Primary<B, S> => defect(error),
          found => {
            errors.push(...found);
            return cancelled(reason());
          },
        );
      step = move();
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
    primary = defect(error);
  }
  // Ask the program itself whether it still has to close. An error does not
  // tell, since it may have come from this function.
  if (source.isLive()) yield* pump(watched(close(iterator, pass)), true);
  return withErrors(primary, errors);
}

/** A program's iterator that knows whether it has ended. */
interface Source<S, A> {
  readonly next: () => IteratorResult<S | Marker, A>;
  readonly throw: (error: unknown) => IteratorResult<S | Marker, A>;
  readonly isLive: () => boolean;
}
const watched = <S, A>(iterator: Steps<S, A>): Source<S, A> => {
  let live = true;
  const watch = (move: () => IteratorResult<S | Marker, A>) => {
    live = false;
    const step = move();
    live = !step.done;
    return step;
  };
  return {
    next: () => watch(() => iterator.next()),
    throw: error => watch(() => iterator.throw(error)),
    isLive: () => live,
  };
};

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
      request.input();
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
      if (isIO(request)) request.input();
      else await request.input(shielded ? shield : signal);
    } catch (error) {
      step = machine.throw(error);
      continue;
    }
    step = machine.next();
  }
  return step.value;
};
