import { drive } from "./exits.ts";
import { gen, type Program, type Steps } from "./program.ts";
import { asksFor, request, type Request } from "./signals.ts";
import type { IfSingle, Single } from "./single.ts";

declare const variance: unique symbol;

/** Its three types are exact. A wider one would cover other requests. */
export interface Operation<K extends symbol, In, Out> {
  (input: In): Program<Out, Request<K, In, Out>>;
  readonly key: K;
  readonly [variance]?: (types: [K, In, Out]) => [K, In, Out];
}

// Two operations with one symbol would answer each other's requests.
const usedKeys = new Set<symbol>();
const claim = (key: symbol, name: string): void => {
  if (usedKeys.has(key)) throw Error(`The key of ${name} already has a use`);
  usedKeys.add(key);
};

/** Ask for an answer. Prefer operation, which also claims the key. */
export const ask = <K extends symbol, In, Out>(
  key: K,
  name: string,
  input: In,
): Program<Out, Request<K, In, Out>> =>
  gen(function* () {
    const answers: Out[] = [];
    const resume = (answer: Out): void => {
      answers.push(answer);
    };
    yield request(key, name, input, resume);
    for (const answer of answers) return answer;
    throw Error(`No handler answered ${name}`);
  });

export const operation =
  <In, Out>() =>
  <K extends symbol>(
    key: K & Single<K>,
    name: string,
  ): Operation<K, In, Out> => {
    claim(key, name);
    return Object.assign((input: In) => ask<K, In, Out>(key, name, input), {
      key,
    });
  };

/** What a handler does with each request, and with the final value. */
export interface Handler<In, Out, S, A, B> {
  readonly answer: (input: In) => Program<Out, S>;
  readonly result: (value: A) => B;
}

/** Handle one operation. Each run calls make, so its state starts fresh. */
export const handleWith =
  <K extends symbol, In, Out, S2, A, B>(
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
        else if (isAsked(signal)) signal.resume(yield* answer(signal.input));
      }
      return result(yield* drive(source[Symbol.iterator](), reply));
    });
  };

/** Answer one operation. The clause's own effects go to its caller. */
export const handle =
  <K extends symbol, In, Out, S2>(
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
