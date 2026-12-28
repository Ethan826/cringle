import { operation } from "./handler.ts";
import type { None } from "./option.ts";
import { gen, type Program, type Request } from "./program.ts";
import type { Failure } from "./result.ts";

type Stop = None | Failure<unknown>;
type Release = () => void | Promise<void>;
type Start<A> = (signal: AbortSignal) => Promise<A>;
type Failed = {
  readonly failed: unknown;
  readonly boundary: "scope" | "finalizer" | "body";
};
type Pending = (signal: AbortSignal) => Promise<Release | undefined>;
type Work =
  | Pending
  | { readonly register: Release }
  | Failed
  | "enter"
  | "leave"
  | "begin"
  | "end";
type Frame = Release[];
type Scopes = { current: Frame; parents: Frame[] };
const key: unique symbol = Symbol("Async");
export type Async = Request<typeof key, Work, void>;
const makeAsync = operation<Work, void>();
const perform = makeAsync(key, "async");

type Cancelled = { readonly _tag: "Cancelled"; readonly reason: unknown };
type Defect = { readonly _tag: "Defect"; readonly error: unknown };
type Primary<A, S> =
  S | Cancelled | Defect | { readonly _tag: "Done"; readonly value: A };
export type Exit<A, S> =
  | Primary<A, S>
  | {
      readonly _tag: "CleanupFailed";
      readonly primary: Primary<A, S>;
      readonly errors: readonly unknown[];
    };

/** Wait for host work. Use acquire if the answer needs releasing. */
export const wait = <A>(start: Start<A>) => step(start);

/** Install the release before returning the resource to the block. */
export const acquire = <A>(
  start: Start<A>,
  release: (value: A) => void | Promise<void>,
) => step(start, release);

/** Register a release in the nearest scope, including on early exit. */
export const defer = (register: Release) => perform({ register });

/** Drain this block's releases before returning control to its caller. */
export const scoped = <A, S extends Stop | Request>(
  body: () => Generator<S, A, unknown>,
): Program<A, S | Async> =>
  gen(function* () {
    yield* perform("enter");
    let exit: Work = "leave";
    try {
      return yield* body();
    } catch (failed) {
      exit = { failed, boundary: "scope" };
      throw failed;
    } finally {
      yield* perform(exit);
    }
  });

/** Run cleanup on every exit from the body, preserving its success value. */
export const ensuring =
  <C extends Stop | Request>(cleanup: Program<unknown, C>) =>
  <A, S extends Stop | Request>(
    body: Program<A, S>,
  ): Program<A, S | C | Async> =>
    gen(function* () {
      try {
        return yield* body;
      } catch (failed) {
        // Give the runner the primary defect before cleanup can replace it.
        yield* perform({ failed, boundary: "body" });
        throw failed;
      } finally {
        yield* finalizer(cleanup);
      }
    });

// During forced closure the runner returns at the end marker. Keep this
// protocol private so callers cannot put more cleanup after that marker.
const finalizer = <S extends Stop | Request>(
  cleanup: Program<unknown, S>,
): Program<void, S | Async> =>
  gen(function* () {
    yield* perform("begin");
    try {
      yield* cleanup;
    } catch (failed) {
      yield* perform({ failed, boundary: "finalizer" });
      throw failed;
    }
    yield* perform("end");
  });

function step<A>(
  start: Start<A>,
  release?: (value: A) => void | Promise<void>,
) {
  return gen(function* () {
    let result: { value: A } | undefined;
    yield* perform(async signal => {
      const value = await start(signal);
      result = { value };
      if (release) return () => release(value);
      return undefined;
    });
    if (!result) throw Error("Missing async response");
    return result.value;
  });
}

type Signal = Stop | Async;
type Stops<S> = Extract<S, Stop>;
type IteratorOf<A, S> = Generator<S, A, unknown>;

const isStop = <S extends Signal>(s: S): s is Stops<S> => s._tag !== "Request";

const cancelled = (signal: AbortSignal): Cancelled => ({
  _tag: "Cancelled",
  reason: signal.reason,
});

function leave(scopes: Scopes): Frame {
  const parent = scopes.parents.pop();
  if (!parent) throw Error("Missing parent scope");
  const releases = scopes.current;
  scopes.current = parent;
  return releases;
}

// Enter synchronously. An abort between pushing the frame and entering
// the generator's try block would leave the wrong frame on top.
function enter(scopes: Scopes) {
  scopes.parents.push(scopes.current);
  scopes.current = [];
}

async function awaitWork(work: Pending, signal: AbortSignal, scopes: Scopes) {
  const release = await work(signal);
  if (release) scopes.current.push(release);
}

const isFailed = (work: Work): work is Failed =>
  typeof work === "object" && "failed" in work;

async function execute<A, S extends Signal>(
  iterator: IteratorOf<A, S>,
  signal: AbortSignal,
  scopes: Scopes,
  errors: unknown[],
): Promise<Primary<A, Stops<S>>> {
  const shield = new AbortController().signal;
  let depth = 0;
  let step = iterator.next();
  while (!step.done) {
    const request = step.value;
    if (isStop(request)) return request;
    if (!perform.matches(request)) throw Error("Unknown async request");
    const work = request.input;
    if (work === "begin") depth++;
    const active = depth ? shield : signal;
    if (work === "leave" || isFailed(work)) {
      if (isFailed(work) && work.boundary === "body")
        return { _tag: "Defect", error: work.failed };
      if (isFailed(work) && work.boundary === "finalizer") depth--;
      else await drain(leave(scopes), errors);
      // Resuming a pending throw lets a surrounding catch observe it.
      // If release also failed, keep the original throw as primary.
      if (isFailed(work)) {
        if (errors.length) return { _tag: "Defect", error: work.failed };
        request.resume();
        step = iterator.next();
        continue;
      }
      if (errors.length) {
        if (active.aborted) return cancelled(active);
        throw new AggregateError(errors.splice(0), "Scope release failed");
      }
    } else if (typeof work === "object") {
      scopes.current.push(work.register);
    } else if (active.aborted) return cancelled(active);
    else if (work === "enter") enter(scopes);
    else if (typeof work === "function") {
      try {
        await awaitWork(work, active, scopes);
      } catch (error) {
        if (active.aborted && Object.is(active.reason, error))
          return cancelled(active);
        throw error;
      }
    }
    if (work === "end") depth--;
    if (!depth && signal.aborted) return cancelled(signal);
    request.resume();
    step = iterator.next();
  }
  return { _tag: "Done", value: step.value };
}

// Only an explicit finalizer grants permission to advance during closure.
// At its last request, return again so yield* cannot restart the caller.
async function close(
  iterator: IteratorOf<unknown, Signal>,
  scopes: Scopes,
  errors: unknown[],
) {
  const shield = new AbortController().signal;
  let depth = 0;
  try {
    let step = iterator.return(undefined);
    while (!step.done) {
      const request = step.value;
      try {
        if (!perform.matches(request))
          throw Error("Stop during cleanup", { cause: request });
        const work = request.input;
        if (work === "begin") depth++;
        if (work === "end") depth--;
        if (isFailed(work)) {
          errors.push(work.failed);
          depth = 0;
          if (work.boundary === "scope") await drain(leave(scopes), errors);
        } else if (work === "leave") await drain(leave(scopes), errors);
        else if (typeof work === "object") scopes.current.push(work.register);
        else if (depth === 0 && work !== "end")
          throw Error(
            "Unexpected yield during cleanup. Use ensuring or defer.",
          );
        else if (work === "enter") enter(scopes);
        else if (typeof work === "function")
          await awaitWork(work, shield, scopes);
        if (depth > 0) request.resume();
      } catch (error) {
        errors.push(error);
        depth = 0;
      }
      step = depth > 0 ? iterator.next() : iterator.return(undefined);
    }
  } catch (error) {
    errors.push(error);
  }
}

async function drain(stack: Release[], errors: unknown[]) {
  for (const release of stack.reverse()) {
    try {
      await release();
    } catch (error) {
      errors.push(error);
    }
  }
}

async function runBranch<A, S extends Signal>(
  source: Program<A, S>,
  signal: AbortSignal,
  onFailure: (cause: unknown) => void,
): Promise<Exit<A, Stops<S>>> {
  if (signal.aborted) return cancelled(signal);
  const scopes: Scopes = { current: [], parents: [] };
  const errors: unknown[] = [];
  let primary: Primary<A, Stops<S>>;
  let iterator: IteratorOf<A, S> | undefined;
  try {
    iterator = source[Symbol.iterator]();
    primary = await execute(iterator, signal, scopes, errors);
  } catch (error) {
    primary = { _tag: "Defect", error };
  }
  if (primary._tag !== "Done") {
    onFailure(primary);
    if (iterator) await close(iterator, scopes, errors);
  }
  while (scopes.parents.length) await drain(leave(scopes), errors);
  await drain(scopes.current, errors);
  if (errors.length) {
    const failed: Exit<A, Stops<S>> = {
      _tag: "CleanupFailed",
      primary,
      errors,
    };
    onFailure(failed);
    return failed;
  }
  return primary;
}

export function run<A, S extends Signal>(
  source: Program<A, S>,
  signal: AbortSignal = new AbortController().signal,
): Promise<Exit<A, Stops<S>>> {
  return runBranch(source, signal, () => {});
}

/** A bounded pair. Cancel the peer on a stop and await both releases.
 * Keep both exits in input order, including simultaneous failures. */
export function both<A, B, L extends Signal, R extends Signal>(
  left: Program<A, L>,
  right: Program<B, R>,
  signal?: AbortSignal,
): Promise<[Exit<A, Stops<L>>, Exit<B, Stops<R>>]> {
  const first = new AbortController();
  const second = new AbortController();
  const linked = (child: AbortController) =>
    signal ? AbortSignal.any([signal, child.signal]) : child.signal;
  return Promise.all([
    runBranch(left, linked(first), cause => second.abort(cause)),
    runBranch(right, linked(second), cause => first.abort(cause)),
  ]);
}
