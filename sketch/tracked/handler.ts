import { drive } from "./exits.ts";
import { gen, type Program, type Steps } from "./program.ts";
import { asksFor, request, type Request } from "./signals.ts";
import type { IfSingle, Single } from "./single.ts";

declare const variance: unique symbol;

/** Its three types are exact. A wider one would cover other requests. */
export interface Operation<K extends string, In, Out> {
  (input: In): Program<Out, Request<K, In, Out>>;
  readonly key: K;
  readonly [variance]?: (types: [K, In, Out]) => [K, In, Out];
}

// Two operations with one key would answer each other's requests. Keys are
// strings, since a literal type and its value cannot differ. The type of a
// unique symbol belongs to its declaration, which can run more than once.
const usedKeys = new Set<string>();
export const claim = <const K extends string>(key: K & Single<K>): K => {
  if (usedKeys.has(key)) throw Error(`The key ${key} already has an operation`);
  usedKeys.add(key);
  return key;
};

/** Ask for an answer. Prefer operation, which also claims the key. */
export const ask = <K extends string, In, Out>(
  key: K,
  input: In,
): Program<Out, Request<K, In, Out>> =>
  gen(function* () {
    const answers: Out[] = [];
    const resume = (answer: Out): void => {
      answers.push(answer);
    };
    yield request(key, input, resume);
    for (const answer of answers) return answer;
    throw Error(`No handler answered ${key}`);
  });

/** Declare an operation. Its key is one string literal, used nowhere else. */
export const operation =
  <In, Out>() =>
  <const K extends string>(key: K & Single<K>): Operation<K, In, Out> => {
    const own: K = claim<K>(key);
    const call = (input: In) => ask<K, In, Out>(own, input);
    return Object.assign(call, { key: own });
  };

// A clause runs under drive, which closes it. If the clause throws while it
// closes, that is a cleanup error, and the program that asked stays closed.
function* forward<S>(signal: S): Steps<S, void> {
  yield signal;
}

/** What a handler does with each request, and with the final value. */
export interface Handler<In, Out, S, A, B> {
  readonly answer: (input: In) => Program<Out, S>;
  readonly result: (value: A) => B;
}

/** Handle one operation. Each run calls make, so its state starts fresh. */
export const handleWith =
  <K extends string, In, Out, S2, A, B>(
    { key }: Operation<K, In, Out> & IfSingle<K>,
    make: () => Handler<In, Out, S2, A, B>,
  ) =>
  <S>(
    source: Program<A, S>,
  ): Program<B, Exclude<S, Request<K, In, Out>> | S2> => {
    type Asked = Request<K, In, Out>;
    const isAsked = (signal: unknown): signal is Asked => asksFor(signal, key);
    const isRest = (signal: S): signal is Exclude<S, Asked> => !isAsked(signal);
    return gen(function* () {
      const { answer, result } = make();
      type Rest = Exclude<S, Asked> | S2;
      function* reply(signal: S): Steps<Rest, void> {
        if (isRest(signal)) yield signal;
        else if (isAsked(signal))
          signal.resume(
            yield* drive(answer(signal.input)[Symbol.iterator](), forward),
          );
      }
      return result(yield* drive(source[Symbol.iterator](), reply));
    });
  };

/** Answer one operation. The clause's own effects go to its caller. */
export const handle =
  <K extends string, In, Out, S2>(
    operation: Operation<K, In, Out> & IfSingle<K>,
    answer: (input: In) => Program<Out, S2>,
  ) =>
  <A, S>(
    source: Program<A, S>,
  ): Program<A, Exclude<S, Request<K, In, Out>> | S2> => {
    const same = (value: A) => value;
    return handleWith<K, In, Out, S2, A, A>(operation, () => ({
      answer,
      result: same,
    }))(source);
  };
