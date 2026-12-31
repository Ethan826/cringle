import { drive, forward } from "./exits.ts";
import { gen, type Program, type Steps } from "./program.ts";
import {
  asksFor,
  mark,
  mayLook,
  request,
  thrown,
  type Request,
} from "./signals.ts";
import type { IfSingle, Single } from "./single.ts";

/**
 * The signals without this very request. Exclude would also drop a request with
 * a narrower input or a wider answer, which another operation made (rule 10).
 */
type Without<S, R> = S extends R ? ([R] extends [S] ? never : S) : S;

/**
 * Its three types are exact. A wider one would cover other requests. A wrapper
 * that copies all its fields is the same operation. The fields have names and
 * no symbol, since each loaded copy of the library would have its own (F58).
 */
export interface Operation<K extends string, In, Out> {
  (input: In): Program<Out, Request<K, In, Out>>;
  readonly key: K;
  /** What identifies it. It is an error only for its stack trace. */
  readonly declaration: Error;
  /** Never there. It makes the types exact. */
  readonly types?: (types: [K, In, Out]) => [K, In, Out];
}

/**
 * Declare an operation. Its key is one string literal. Each call makes another
 * operation, also with a key that is in use, and only its own handlers answer
 * it (rule 10). Keys are strings, since a literal type and its value cannot
 * differ. The type of a unique symbol belongs to its declaration, which can run
 * more than once.
 */
export const operation =
  <In, Out>() =>
  <const K extends string>(key: K & Single<K>): Operation<K, In, Out> => {
    const own: K = key;
    const declaration = Error(`${own} was declared here`);
    const call = (input: In): Program<Out, Request<K, In, Out>> =>
      gen(function* () {
        const answers: Out[] = [];
        const resume = (answer: Out): void => {
          answers.push(answer);
        };
        yield request(own, declaration, input, resume);
        for (const answer of answers) return answer;
        throw Error(`No handler answered ${own}`);
      });
    return Object.assign(call, { key: own, declaration });
  };

/** What a handler does with each request, and with the final value. */
export interface Handler<In, Out, S, A, B> {
  readonly answer: (input: In) => Program<Out, S>;
  readonly result: (value: A) => B;
}

/** Handle one operation. Each run calls make, so its state starts fresh. */
export const handleWith =
  <K extends string, In, Out, S2, A, B>(
    operation: Operation<K, In, Out> & IfSingle<K>,
    make: () => Handler<In, Out, S2, A, B>,
  ) =>
  <S>(
    source: Program<A, S>,
  ): Program<B, Without<S, Request<K, In, Out>> | S2> => {
    type Asked = Request<K, In, Out>;
    const isAsked = (signal: unknown): signal is Asked =>
      asksFor(signal, operation.declaration);
    const isRest = (signal: S): signal is Without<S, Asked> => !isAsked(signal);
    return gen(function* () {
      const { answer, result } = make();
      type Rest = Without<S, Asked> | S2;
      function* reply(signal: S): Steps<Rest, void> {
        if (isRest(signal)) yield signal;
        // Under drive, a clause that throws while it closes leaves the
        // program that asked closed.
        else if (isAsked(signal)) {
          let given: Out;
          // Outside cleanup, the runner looks for an abort at these two markers.
          // Without them, a loop could ask a clause that takes no step forever
          // (F46, F50).
          try {
            given = yield* drive(
              answer(signal.input)[Symbol.iterator](),
              forward,
            );
          } catch (error) {
            if (mayLook()) yield mark("answered", thrown(error));
            throw error;
          }
          if (mayLook()) yield mark("answered");
          signal.resume(given);
        }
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
  ): Program<A, Without<S, Request<K, In, Out>> | S2> => {
    const same = (value: A) => value;
    return handleWith<K, In, Out, S2, A, A>(operation, () => ({
      answer,
      result: same,
    }))(source);
  };
