// The three effects the library supplies: IO, waiting and open scopes.
import { fail, type Failure } from "../do/result.ts";
import { drive, guard, type Note } from "./exits.ts";
import { gen, type Program, type Steps } from "./program.ts";
import {
  async,
  io,
  isReservation,
  reservation,
  type Ask,
  type Async,
  type IO,
  type Reservation,
} from "./signals.ts";

export type { Async, IO } from "./signals.ts";

type Take<A> = (value: A) => void;
const stepToken = Symbol("step");

/**
 * A program that does one step of work outside itself. Only this file can make
 * one, or hand its result over inside the step, before any other code of the
 * program can run. The private field keeps copies and imitations out, both in
 * the types and at run time.
 */
class HostStep<A, S> implements Program<A, S> {
  readonly #make: (take: Take<A>) => Program<A, S>;
  // JavaScript can reach this constructor through any step, so it asks for a
  // token that only this file has.
  constructor(token: symbol, make: (take: Take<A>) => Program<A, S>) {
    if (token !== stepToken) throw Error("Only the library makes steps");
    this.#make = make;
  }
  [Symbol.iterator](): Steps<S, A> {
    return this.#make(() => {})[Symbol.iterator]();
  }
  static taking<A, S>(step: HostStep<A, S>, take: Take<A>): Program<A, S> {
    return step.#make(take);
  }
}
export type Step<A, S> = HostStep<A, S>;

const step = <A, S>(make: (take: Take<A>) => Program<A, S>): Step<A, S> =>
  new HostStep(stepToken, make);

/** Do synchronous work when the program reaches this step. */
export const sync = <A>(work: () => A): Step<A, IO> =>
  step(take =>
    gen(function* () {
      let result: { value: A } | undefined;
      yield io(() => {
        result = { value: work() };
        take(result.value);
      });
      if (!result) throw Error("The runner skipped IO");
      return result.value;
    }),
  );

/** Wait for a promise that starts when the program reaches this step. */
export const promise = <A>(
  start: (signal: AbortSignal) => Promise<A>,
): Step<A, Async> =>
  step(take =>
    gen(function* () {
      let result: { value: A } | undefined;
      yield async(async signal => {
        result = { value: await start(signal) };
        take(result.value);
      });
      if (!result) throw Error("The runner skipped a wait");
      return result.value;
    }),
  );

/** How to do work that may throw, and what a thrown value becomes. */
interface Attempt<Work, E> {
  readonly try: Work;
  readonly catch: (thrown: unknown) => E;
}

const orFail = <A, S, E>(
  work: Step<A, S>,
  toError: (thrown: unknown) => E,
): Step<A, S | Failure<E>> =>
  step(take =>
    gen(function* () {
      try {
        return yield* HostStep.taking(work, take);
      } catch (thrown) {
        return yield* fail(toError(thrown));
      }
    }),
  );

const try_ = <A, const E>(
  options: Attempt<() => A, E>,
): Step<A, IO | Failure<E>> => orFail(sync(options.try), options.catch);
/** Do IO that may throw, and turn what it throws into a typed failure. */
export { try_ as try };

/** Turn a rejection into a typed failure. Cancellation passes through. */
export const tryPromise = <A, const E>(
  options: Attempt<(signal: AbortSignal) => Promise<A>, E>,
): Step<A, Async | Failure<E>> => orFail(promise(options.try), options.catch);

type Release<C> = () => Program<unknown, C>;
/** Takes over the release of something that has just been opened. */
type Commit<C> = (release: Release<C>) => void;
/** The program opened something whose release has effects C. */
export type Scope<C> = Reservation<Commit<C>>;
type Releases<S> = S extends Reservation<Commit<infer C>> ? C : never;
type WithoutScope<S> = Exclude<S, Scope<unknown>>;

// Finds the scope that will own a resource, before the resource is opened.
const reserve = <C>(): Program<Commit<C>, Scope<C>> =>
  gen(function* () {
    const commits: Commit<C>[] = [];
    yield reservation<Commit<C>>(commit => {
      commits.push(commit);
    });
    for (const commit of commits) return commit;
    throw Error("No scope around the request");
  });

/** Release this when the nearest scope ends. */
export const addFinalizer = <C extends Ask>(
  release: Program<unknown, C>,
): Program<void, Scope<C>> =>
  gen(function* () {
    const commit = yield* reserve<C>();
    commit(() => release);
  });

/**
 * Open something in one step and release it when the nearest scope ends. The
 * scope is known before the open and owns the result before the step is over,
 * so a cancellation cannot come between the two.
 */
export const acquireRelease = <A, S, C extends Ask>(
  open: Step<A, S>,
  release: (value: A) => Program<unknown, C>,
): Program<A, S | Scope<C>> =>
  gen(function* () {
    const commit = yield* reserve<C>();
    return yield* HostStep.taking(open, value => commit(() => release(value)));
  });

// Building a release runs the caller's code, so a throw there is a failed
// release like any other.
const drain = <C>(releases: Release<C>[], note: Note): Program<void, C> =>
  gen(function* () {
    for (let next = releases.pop(); next; next = releases.pop())
      try {
        yield* next();
      } catch (error) {
        yield* note(error);
      }
  });

/** Release what the block opened, newest first, before its caller continues. */
export const scoped = <A, S>(
  source: Program<A, S>,
): Program<A, WithoutScope<S> | Releases<S>> => {
  type Rest = WithoutScope<S>;
  const isScope = (signal: unknown): signal is Scope<Releases<S>> =>
    isReservation(signal);
  const isRest = (signal: unknown): signal is Rest => !isScope(signal);
  return gen(function* () {
    const releases: Release<Releases<S>>[] = [];
    const commit = (release: Release<Releases<S>>): void => {
      releases.push(release);
    };
    function* reply(signal: S): Steps<Rest, void> {
      if (isScope(signal)) signal.resume(commit);
      else if (isRest(signal)) yield signal;
    }
    const body = gen(() => drive(source[Symbol.iterator](), reply));
    return yield* guard(body, note => drain(releases, note));
  });
};
