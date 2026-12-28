import { drive } from "./exits.ts";
import { gen, type Program, type Steps } from "./program.ts";
import { asksFor, request, type Request } from "./signals.ts";

type IsUnion<K, All = K> = K extends unknown
  ? [All] extends [K]
    ? false
    : true
  : never;
type UniqueKey<K extends symbol> = symbol extends K
  ? never
  : IsUnion<K> extends true
    ? never
    : K;

export interface Operation<K extends symbol, In, Out> {
  (input: In): Program<Out, Request<K, In, Out>>;
  readonly key: K;
}

const ask = <K extends symbol, In, Out>(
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
    key: K & UniqueKey<K>,
    name: string,
  ): Operation<K, In, Out> =>
    Object.assign((input: In) => ask<K, In, Out>(key, name, input), { key });

/** What a handler does with each request, and with the final value. */
export interface Handler<In, Out, S, A, B> {
  readonly answer: (input: In) => Program<Out, S>;
  readonly result: (value: A) => B;
}

/** Handle one operation. Each run calls make, so its state starts fresh. */
export const handleWith =
  <K extends symbol, In, Out, S2, A, B>(
    { key }: Operation<K, In, Out>,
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
    operation: Operation<K, In, Out>,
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
