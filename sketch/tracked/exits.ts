import { gen, type Program, type Steps } from "./program.ts";
import {
  caught,
  cleanupChange,
  isMarker,
  isOwnEnd,
  mark,
  markOwnEnd,
  nextThrown,
  report,
  spoiled,
  thrown,
  whileClosing,
  withMore,
  withoutLeaving,
  type Caught,
  type Leaving,
  type Marker,
  type Request,
} from "./signals.ts";

export type Reply<S, S2> = (signal: S) => Steps<S2, void>;

/** A program's iterator that knows whether it has ended. */
export interface Source<S, A> {
  readonly next: () => IteratorResult<S | Marker, A>;
  readonly throw: (error: unknown) => IteratorResult<S | Marker, A>;
  readonly isLive: () => boolean;
}
export const watched = <S, A>(iterator: Steps<S, A>): Source<S, A> => {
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

// Runs a program to its end. An error thrown by a reply, or by the runner, is
// thrown at the step that asked. If this generator is closed, so is the program.
export function* drive<S, A, S2>(
  iterator: Steps<S, A>,
  reply: Reply<S, S2>,
): Steps<S2, A> {
  const source = watched(iterator);
  try {
    let step = source.next();
    while (!step.done) {
      const signal = step.value;
      let move = source.next;
      try {
        if (isMarker(signal)) yield signal;
        else yield* reply(signal);
      } catch (error) {
        move = () => source.throw(error);
      }
      step = move();
    }
    return step.value;
  } finally {
    if (source.isLive()) yield* close(iterator, reply);
  }
}

// A block has ended in the plain finally of a closing program. The finally
// cannot go on after it (P1), so its error and the early end are reported here.
function* reportCut(marker: Marker): Steps<never, void> {
  for (const found of nextThrown(marker)) yield report(found);
  const message =
    "A closing finally ended early. Put ensuring around the block.";
  yield report(caught(Error(message)));
}

/** Passes on every signal of a program that runs under `drive`. */
export function* forward<S>(signal: S): Steps<S, void> {
  yield signal;
}

// Closes a program early. If a closing generator finishes after next instead
// of return, JavaScript resumes the caller of yield*. So next is safe only
// between the cleanup markers, or when the sender said it has more to do. A
// closer always ends with closed, and whoever is closing it answers with return.
// If an error is on its way out meanwhile, each marker says so. A recovery
// closes its program by itself, and its last marker says that too.
export function* close<S, S2>(
  iterator: Steps<S, unknown>,
  reply: Reply<S, S2>,
  leaving?: Leaving,
  last: () => Marker = () => mark("closed", leaving),
): Steps<S2, void> {
  const shut = () => whileClosing(() => iterator.return(undefined));
  let move = shut;
  let depth = 0;
  let closed = false;
  try {
    while (!closed) {
      let signal: S | Marker;
      try {
        const step = move();
        if (step.done) break;
        signal = step.value;
      } catch (error) {
        closed = true;
        yield report(caught(error));
        break;
      }
      const advance = () => iterator.next();
      let isAhead = false;
      if (isMarker(signal)) {
        depth += cleanupChange(signal);
        isAhead = signal.more;
        // The runner may stop at the marker, so the cut is reported before it.
        const isCut = depth === 0 && isOwnEnd(signal);
        if (isCut) yield* reportCut(signal);
        yield withMore(isCut ? withoutLeaving(signal) : signal, leaving);
      } else if (depth === 0) {
        const message = "Unexpected request during cleanup. Use ensuring.";
        yield report(caught(Error(message)));
      }
      move = depth > 0 || isAhead ? advance : shut;
      if (isMarker(signal) || depth === 0) continue;
      try {
        yield* reply(signal);
      } catch (error) {
        move = () => iterator.throw(error);
      }
    }
    closed = true;
  } finally {
    if (closed) yield last();
    else yield* close(iterator, reply, leaving);
  }
}

/** Thrown at the end of a block that succeeded but whose cleanup failed. */
export class CleanupError extends Error {
  readonly value: unknown;
  readonly errors: readonly unknown[];
  constructor(value: unknown, errors: readonly unknown[]) {
    super("Cleanup failed after the block succeeded");
    this.name = "CleanupError";
    this.value = value;
    this.errors = errors;
  }
}

/** Takes each error of a cleanup when it is thrown. */
export type Note = (error: unknown) => Steps<never, void>;

// Runs cleanup on every exit. If the block succeeded, cleanup errors are thrown
// together at the end. Otherwise another exit is on its way, and each one is
// reported beside it at once, so that they stay in order.
export const guard = <A, S, C>(
  body: Program<A, S>,
  cleanup: (note: Note) => Program<unknown, C>,
): Program<A, S | C> =>
  gen(function* () {
    let done: { value: A } | undefined;
    let leaving: Leaving | undefined;
    try {
      done = { value: yield* body };
    } catch (error) {
      leaving = thrown(error);
      throw error;
    } finally {
      yield mark("cleanup");
      const parts: Caught[] = [];
      yield* cleanup(function* (error) {
        const found = caught(error);
        if (done) parts.push(found);
        else yield report(found);
      });
      const errors = parts.map(({ error }) => error);
      const failure =
        done && errors.length
          ? new CleanupError(done.value, errors)
          : undefined;
      if (failure) leaving = spoiled(failure, parts);
      yield done || leaving ? markOwnEnd("cleaned", leaving) : mark("cleaned");
      if (failure) throw failure;
    }
    return done.value;
  });

const noting = <S>(program: Program<unknown, S>, note: Note) =>
  gen(function* () {
    try {
      yield* program;
    } catch (error) {
      yield* note(error);
    }
  });

/** Run cleanup on every exit. The compiler rejects cleanup that can stop. */
export const ensuring =
  <C extends Request>(cleanup: Program<unknown, C>) =>
  <A, S>(body: Program<A, S>): Program<A, S | C> =>
    guard(
      gen(() => drive(body[Symbol.iterator](), forward)),
      note => noting(cleanup, note),
    );
