import type { None } from "./option.ts";
import type { Failure } from "./result.ts";
import { run as inspect } from "./stop.ts";

type Stop = None | Failure<unknown>;

// The key identifies the operation. The name is only for people to read.
// A handler answers by calling resume, so the answer keeps its type.
export interface Request<K extends symbol = symbol, In = unknown, Out = never> {
  readonly _tag: "Request";
  readonly key: K;
  readonly name: string;
  readonly input: In;
  readonly resume: (answer: Out) => void;
}

export interface Program<A, S extends Stop | Request> {
  [Symbol.iterator](): Generator<S, A, unknown>;
}

export const gen = <S extends Stop | Request, A>(
  body: () => Generator<S, A, unknown>,
): Program<A, S> => ({ [Symbol.iterator]: body });

// Widening R.succeed(a) keeps Failure<never> in the type. This adds no signal.
export const succeed = <A>(value: A): Program<A, never> =>
  gen(function* () {
    return value;
  });

export const map =
  <A, B>(f: (a: A) => B) =>
  <S extends Stop | Request>(source: Program<A, S>): Program<B, S> =>
    gen(function* () {
      return f(yield* source);
    });

// Interpret only terminal signals. A resumable request needs a handler first.
export function run<A, S extends Stop>(
  source: Program<A, S>,
): S | { readonly _tag: "Done"; readonly value: A } {
  const step = inspect(() => source[Symbol.iterator]());
  return step.done ? { _tag: "Done", value: step.value } : step.value;
}
