import { gen, type Program, type Request } from "./program.ts";
import type { None } from "./option.ts";
import type { Failure } from "./result.ts";

type Signal = None | Failure<unknown> | Request;

// Removing a request from a union is only safe when its key is one unique
// symbol. The type symbol, or a union of keys, would remove other operations.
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
  readonly matches: (signal: Signal) => signal is Request<K, In, Out>;
  // TypeScript does not narrow a generic union when matches returns false.
  readonly leaves: <S extends Signal>(
    signal: S,
  ) => signal is Exclude<S, Request<K, In, Out>>;
}

/** Choose the input and answer types, then name each operation with a unique key. */
export const operation =
  <In, Out>() =>
  <K extends symbol>(
    key: K & UniqueKey<K>,
    name: string,
  ): Operation<K, In, Out> => {
    const ask = (input: In): Program<Out, Request<K, In, Out>> =>
      gen(function* () {
        const answers: Out[] = [];
        const resume = (answer: Out): void => {
          answers.push(answer);
        };
        yield { _tag: "Request", key, name, input, resume };
        for (const answer of answers) return answer;
        throw Error(`No handler answered ${name}`);
      });
    const matches = (signal: Signal): signal is Request<K, In, Out> =>
      signal._tag === "Request" && signal.key === key;
    const leaves = <S extends Signal>(
      signal: S,
    ): signal is Exclude<S, Request<K, In, Out>> => !matches(signal);
    return Object.assign(ask, { matches, leaves });
  };

type Clause<S, S2> = {
  /** Answers a signal, or returns undefined to pass it on. */
  readonly answer: (signal: S) => Generator<S2, void, unknown> | undefined;
  readonly forward: (signal: S) => Generator<S2, void, unknown>;
};

// Drives an iterator to its end. If the caller closes this generator early,
// or a clause throws, the inner iterator closes too.
function* drive<S, A, S2>(
  iterator: Generator<S, A, unknown>,
  clause: Clause<S, S2>,
): Generator<S2, A, unknown> {
  let finished = false;
  try {
    let step = iterator.next();
    while (!step.done) {
      yield* clause.answer(step.value) ?? clause.forward(step.value);
      step = iterator.next();
    }
    finished = true;
    return step.value;
  } finally {
    if (!finished) yield* close(iterator, clause);
  }
}

// Calling next on a closing generator can resume the caller of yield*, which
// would run code after a stop. Only the runner knows when that is safe, and it
// says so by resuming a signal passed on to it, as it does inside ensuring.
// Until then refuse each request and keep closing.
function* close<S, S2>(
  iterator: Generator<S, unknown, unknown>,
  clause: Clause<S, S2>,
  refusedBefore = false,
): Generator<S2, void, unknown> {
  let resumed = false;
  let refused = refusedBefore;
  let finished = false;
  try {
    let step = iterator.return(undefined);
    while (!step.done) {
      const answer = clause.answer(step.value);
      if (answer && !resumed) {
        refused = true;
        step = iterator.return(undefined);
        continue;
      }
      yield* answer ?? clause.forward(step.value);
      resumed = true;
      step = iterator.next();
    }
    finished = true;
  } finally {
    if (!finished) yield* close(iterator, clause, refused);
  }
  if (refused) throw Error("Unexpected request during cleanup");
}

/**
 * Answers one operation. Requests and stops of the clause go to the caller,
 * so a clause that asks for its own operation leaves that operation open.
 */
export const handle =
  <K extends symbol, In, Out, S2 extends Signal>(
    operation: Operation<K, In, Out>,
    clause: (input: In) => Program<Out, S2>,
  ) =>
  <A, S extends Signal>(
    source: Program<A, S>,
  ): Program<A, Exclude<S, Request<K, In, Out>> | S2> =>
    gen(function* () {
      function* reply(request: Request<K, In, Out>) {
        request.resume(yield* clause(request.input));
      }
      function* forward(signal: S) {
        if (operation.leaves(signal)) yield signal;
      }
      type Rest = Exclude<S, Request<K, In, Out>> | S2;
      return yield* drive<S, A, Rest>(source[Symbol.iterator](), {
        answer: signal =>
          operation.matches(signal) ? reply(signal) : undefined,
        forward,
      });
    });
