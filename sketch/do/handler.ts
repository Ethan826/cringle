import { gen, type Program, type Request } from './program.ts'
import type { None } from './option.ts'
import type { Failure } from './result.ts'

type Signal = None | Failure<unknown> | Request

// Removing a request from a union is only safe when its key is one unique
// symbol. The type symbol, or a union of keys, would remove other operations.
type IsUnion<K, All = K> = K extends unknown
  ? [All] extends [K]
    ? false
    : true
  : never
type UniqueKey<K extends symbol> = symbol extends K
  ? never
  : IsUnion<K> extends true
    ? never
    : K

export interface Operation<K extends symbol, In, Out> {
  (input: In): Program<Out, Request<K, In, Out>>
  readonly matches: (signal: Signal) => signal is Request<K, In, Out>
  // TypeScript does not narrow a generic union when matches returns false.
  readonly leaves: <S extends Signal>(
    signal: S,
  ) => signal is Exclude<S, Request<K, In, Out>>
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
        const answers: Out[] = []
        const resume = (answer: Out): void => {
          answers.push(answer)
        }
        yield { _tag: 'Request', key, name, input, resume }
        for (const answer of answers) return answer
        throw Error(`No handler answered ${name}`)
      })
    const matches = (signal: Signal): signal is Request<K, In, Out> =>
      signal._tag === 'Request' && signal.key === key
    const leaves = <S extends Signal>(
      signal: S,
    ): signal is Exclude<S, Request<K, In, Out>> => !matches(signal)
    return Object.assign(ask, { matches, leaves })
  }

// Drives an iterator to its end and passes each signal to answer. If the
// caller closes this generator early, or answer throws, it closes the inner
// iterator too. Cleanup may make requests, so closing uses the same loop.
function* drive<S, A, S2>(
  iterator: Generator<S, A, unknown>,
  start: () => IteratorResult<S, A>,
  answer: (signal: S) => Generator<S2, void, unknown>,
): Generator<S2, A, unknown> {
  let step = start()
  let finished = false
  try {
    while (!step.done) {
      yield* answer(step.value)
      step = iterator.next()
    }
    finished = true
    return step.value
  } finally {
    if (!finished) yield* drive(iterator, () => stop(iterator), answer)
  }
}

// The value of a closed block is discarded, so undefined never reaches a caller.
const stop = <S, A>(
  iterator: Generator<S, A | undefined, unknown>,
): IteratorResult<S, A | undefined> => iterator.return(undefined)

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
      const iterator = source[Symbol.iterator]()
      return yield* drive(iterator, () => iterator.next(), function* (signal) {
        if (operation.leaves(signal)) yield signal
        else if (operation.matches(signal))
          signal.resume(yield* clause(signal.input))
      })
    })
