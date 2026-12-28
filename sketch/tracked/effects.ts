// The three effects the library supplies: IO, waiting and open scopes.
import { fail, type Failure } from "../do/result.ts";
import { drive, guard } from "./exits.ts";
import { ask, claim, operation } from "./handler.ts";
import { gen, type Program, type Steps } from "./program.ts";
import { asksFor, type Request } from "./signals.ts";

const ioKey = "cringle/IO";
const asyncKey = "cringle/Async";
const scopeKey = claim("cringle/Scope");
type Work = () => void;
type Wait = (signal: AbortSignal) => Promise<void>;

/** The program does synchronous work outside itself. */
export type IO = Request<typeof ioKey, Work, void>;
/** The program waits for a promise. */
export type Async = Request<typeof asyncKey, Wait, void>;

const makeIO = operation<Work, void>();
const makeAsync = operation<Wait, void>();
const performIO = makeIO(ioKey);
const performAsync = makeAsync(asyncKey);
export const isIO = (signal: unknown): signal is IO => asksFor(signal, ioKey);
export const isAsync = (signal: unknown): signal is Async =>
  asksFor(signal, asyncKey);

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
      yield* performIO(() => {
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
      yield* performAsync(async signal => {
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
export type Scope<C> = Request<typeof scopeKey, void, Commit<C>>;
type Releases<S> =
  S extends Request<typeof scopeKey, void, Commit<infer C>> ? C : never;
type WithoutScope<S> = S extends { readonly key: typeof scopeKey } ? never : S;

// Finds the scope that will own a resource, before the resource is opened.
const reserve = <C>(): Program<Commit<C>, Scope<C>> =>
  ask<typeof scopeKey, void, Commit<C>>(scopeKey, undefined);

/** Release this when the nearest scope ends. */
export const addFinalizer = <C extends Request>(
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
export const acquireRelease = <A, S, C extends Request>(
  open: Step<A, S>,
  release: (value: A) => Program<unknown, C>,
): Program<A, S | Scope<C>> =>
  gen(function* () {
    const commit = yield* reserve<C>();
    return yield* HostStep.taking(open, value => commit(() => release(value)));
  });

// Building a release runs the caller's code, so a throw there is a failed
// release like any other.
const drain = <C>(releases: Release<C>[]): Program<unknown[], C> =>
  gen(function* () {
    const errors: unknown[] = [];
    for (let next = releases.pop(); next; next = releases.pop())
      try {
        yield* next();
      } catch (error) {
        errors.push(error);
      }
    return errors;
  });

/** Release what the block opened, newest first, before its caller continues. */
export const scoped = <A, S>(
  source: Program<A, S>,
): Program<A, WithoutScope<S> | Releases<S>> => {
  type Rest = WithoutScope<S>;
  const isScope = (signal: unknown): signal is Scope<Releases<S>> =>
    asksFor(signal, scopeKey);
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
    return yield* guard(body, () => drain(releases));
  });
};
