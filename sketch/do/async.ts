import { operation } from './handler.ts'
import type { None } from './option.ts'
import { gen, type Program, type Request } from './program.ts'
import type { Failure } from './result.ts'

type Stop = None | Failure<unknown>
type Release = () => void | Promise<void>
type Start<A> = (signal: AbortSignal) => Promise<A>
type Work = (signal: AbortSignal) => Promise<Release | undefined>
const key: unique symbol = Symbol('Async')
export type Async = Request<typeof key, Work, void>
const makeAsync = operation<Work, void>()
const perform = makeAsync(key, 'async')

type Cancelled = { readonly _tag: 'Cancelled'; readonly reason: unknown }
type Defect = { readonly _tag: 'Defect'; readonly error: unknown }
type Primary<A, S> =
  S | Cancelled | Defect | { readonly _tag: 'Done'; readonly value: A }
export type Exit<A, S> =
  | Primary<A, S>
  | {
      readonly _tag: 'CleanupFailed'
      readonly primary: Primary<A, S>
      readonly errors: readonly unknown[]
    }

/** Wait for host work. Use acquire if the answer needs releasing. */
export const wait = <A>(start: Start<A>) => step(start)

/** Install the release before returning the resource to the block. */
export const acquire = <A>(
  start: Start<A>,
  release: (value: A) => void | Promise<void>,
) => step(start, release)

/** Register a release for this run, including early exit. */
export const defer = (release: Release) => perform(async () => release)

function step<A>(
  start: Start<A>,
  release?: (value: A) => void | Promise<void>,
) {
  return gen(function* () {
    let result: { value: A } | undefined
    yield* perform(async (signal) => {
      const value = await start(signal)
      result = { value }
      if (release) return () => release(value)
      return undefined
    })
    if (!result) throw Error('Missing async response')
    return result.value
  })
}

type Signal = Stop | Async
type Stops<S> = Extract<S, Stop>
type IteratorOf<A, S> = Generator<S, A, unknown>

const isStop = <S extends Signal>(s: S): s is Stops<S> => s._tag !== 'Request'

const cancelled = (signal: AbortSignal): Cancelled => ({
  _tag: 'Cancelled',
  reason: signal.reason,
})

// Wait for the operation even if it ignores abort. Dropping a late
// acquisition would lose its release. Never advance after observing abort.
async function execute<A, S extends Signal>(
  iterator: IteratorOf<A, S>,
  signal: AbortSignal,
  stack: Release[],
): Promise<Primary<A, Stops<S>>> {
  let step = iterator.next()
  while (!step.done) {
    const request = step.value
    if (isStop(request)) return request
    if (request._tag !== 'Request' || request.key !== key)
      throw Error('Async runner cannot answer this request')
    if (signal.aborted) return cancelled(signal)
    try {
      const release = await request.input(signal)
      if (release) stack.push(release)
    } catch (error) {
      if (signal.aborted && Object.is(signal.reason, error))
        return cancelled(signal)
      throw error
    }
    if (signal.aborted) return cancelled(signal)
    request.resume()
    step = iterator.next()
  }
  return { _tag: 'Done', value: step.value }
}

// Resuming a yield in a closing finally can resume its caller after
// yield*. Keep asynchronous cleanup on the release stack instead.
function close(iterator: IteratorOf<unknown, Signal>, errors: unknown[]) {
  try {
    let step = iterator.return(undefined)
    while (!step.done) {
      errors.push(
        Error(
          'Unexpected yield during cleanup. Register a release with defer.',
        ),
      )
      step = iterator.return(undefined)
    }
  } catch (error) {
    errors.push(error)
  }
}

async function drain(stack: Release[], errors: unknown[]) {
  for (const release of stack.reverse()) {
    try {
      await release()
    } catch (error) {
      errors.push(error)
    }
  }
}

async function scoped<A, S extends Signal>(
  source: Program<A, S>,
  signal: AbortSignal,
  onFailure: (cause: unknown) => void,
): Promise<Exit<A, Stops<S>>> {
  if (signal.aborted) return cancelled(signal)
  const stack: Release[] = []
  const errors: unknown[] = []
  let primary: Primary<A, Stops<S>>
  let iterator: IteratorOf<A, S> | undefined
  try {
    iterator = source[Symbol.iterator]()
    primary = await execute(iterator, signal, stack)
  } catch (error) {
    primary = { _tag: 'Defect', error }
  }
  if (primary._tag !== 'Done') {
    onFailure(primary)
    if (iterator) close(iterator, errors)
  }
  await drain(stack, errors)
  if (errors.length) {
    const failed: Exit<A, Stops<S>> = { _tag: 'CleanupFailed', primary, errors }
    onFailure(failed)
    return failed
  }
  return primary
}

export function run<A, S extends Signal>(
  source: Program<A, S>,
  signal: AbortSignal = new AbortController().signal,
): Promise<Exit<A, Stops<S>>> {
  return scoped(source, signal, () => {})
}

/** A bounded pair. Cancel the peer on a stop and await both releases.
 * Keep both exits in input order, including simultaneous failures. */
export function both<A, B, L extends Signal, R extends Signal>(
  left: Program<A, L>,
  right: Program<B, R>,
  signal?: AbortSignal,
): Promise<[Exit<A, Stops<L>>, Exit<B, Stops<R>>]> {
  const first = new AbortController()
  const second = new AbortController()
  const linked = (child: AbortController) =>
    signal ? AbortSignal.any([signal, child.signal]) : child.signal
  return Promise.all([
    scoped(left, linked(first), (cause) => second.abort(cause)),
    scoped(right, linked(second), (cause) => first.abort(cause)),
  ])
}
