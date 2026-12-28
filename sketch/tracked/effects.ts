// The three effects the library supplies: IO, waiting and open scopes.
import { fail, type Failure } from "../do/result.ts";
import { drive, guard } from "./exits.ts";
import { operation } from "./handler.ts";
import { gen, type Program, type Steps } from "./program.ts";
import { asksFor, mark, type Request } from "./signals.ts";

const ioKey: unique symbol = Symbol("IO");
const asyncKey: unique symbol = Symbol("Async");
const scopeKey: unique symbol = Symbol("Scope");
type Work = () => void;
type Wait = (signal: AbortSignal) => Promise<void>;

/** The program does synchronous work outside itself. */
export type IO = Request<typeof ioKey, Work, void>;
/** The program waits for a promise. */
export type Async = Request<typeof asyncKey, Wait, void>;

const makeIO = operation<Work, void>();
const makeAsync = operation<Wait, void>();
const performIO = makeIO(ioKey, "IO");
const performAsync = makeAsync(asyncKey, "Async");
export const isIO = (signal: unknown): signal is IO => asksFor(signal, ioKey);
export const isAsync = (signal: unknown): signal is Async =>
  asksFor(signal, asyncKey);

/** Do synchronous work when the program reaches this step. */
export const sync = <A>(work: () => A): Program<A, IO> =>
  gen(function* () {
    let result: { value: A } | undefined;
    yield* performIO(() => {
      result = { value: work() };
    });
    if (!result) throw Error("The runner skipped IO");
    return result.value;
  });

/** Wait for a promise that starts when the program reaches this step. */
export const promise = <A>(
  start: (signal: AbortSignal) => Promise<A>,
): Program<A, Async> =>
  gen(function* () {
    let result: { value: A } | undefined;
    yield* performAsync(async signal => {
      result = { value: await start(signal) };
    });
    if (!result) throw Error("The runner skipped a wait");
    return result.value;
  });

/** How to do work that may throw, and what a thrown value becomes. */
interface Attempt<Work, E> {
  readonly try: Work;
  readonly catch: (thrown: unknown) => E;
}

const orFail = <A, S, E>(
  work: Program<A, S>,
  toError: (thrown: unknown) => E,
): Program<A, S | Failure<E>> =>
  gen(function* () {
    try {
      return yield* work;
    } catch (thrown) {
      return yield* fail(toError(thrown));
    }
  });

const try_ = <A, const E>(
  options: Attempt<() => A, E>,
): Program<A, IO | Failure<E>> => orFail(sync(options.try), options.catch);
/** Do IO that may throw, and turn what it throws into a typed failure. */
export { try_ as try };

/** Turn a rejection into a typed failure. Cancellation passes through. */
export const tryPromise = <A, const E>(
  options: Attempt<(signal: AbortSignal) => Promise<A>, E>,
): Program<A, Async | Failure<E>> =>
  orFail(promise(options.try), options.catch);

type Slot<C> = { release?: Program<unknown, C> };
/** The program opened something whose release has effects C. */
export type Scope<C> = Request<typeof scopeKey, Slot<C>, void>;
type Releases<S> =
  S extends Request<typeof scopeKey, Slot<infer C>, void> ? C : never;
type WithoutScope<S> = S extends { readonly key: typeof scopeKey } ? never : S;

const register = <C>(slot: Slot<C>): Program<void, Scope<C>> => {
  const makeRegister = operation<Slot<C>, void>();
  const enter = makeRegister(scopeKey, "Scope");
  return enter(slot);
};

/** Release this when the nearest scope ends. */
export const addFinalizer = <C extends Request>(release: Program<unknown, C>) =>
  register({ release });

/**
 * Open something and release it when the nearest scope ends. The scope learns
 * of it first, and the program cannot be canceled between open and release.
 */
export const acquireRelease = <A, S, C extends Request>(
  open: Program<A, S>,
  release: (value: A) => Program<unknown, C>,
): Program<A, S | Scope<C>> =>
  gen(function* () {
    const slot: Slot<C> = {};
    yield* register(slot);
    try {
      yield mark("mask");
      const value = yield* open;
      slot.release = release(value);
      return value;
    } finally {
      yield mark("unmask");
    }
  });

const drain = <C>(slots: Slot<C>[]): Program<unknown[], C> =>
  gen(function* () {
    const errors: unknown[] = [];
    for (let slot = slots.pop(); slot; slot = slots.pop())
      try {
        if (slot.release) yield* slot.release;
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
    const slots: Slot<Releases<S>>[] = [];
    function* reply(signal: S): Steps<Rest, void> {
      if (isScope(signal)) {
        slots.push(signal.input);
        signal.resume();
      } else if (isRest(signal)) yield signal;
    }
    const body = gen(() => drive(source[Symbol.iterator](), reply));
    return yield* guard(body, () => drain(slots));
  });
};
