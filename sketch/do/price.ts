import * as P from './program.ts'
import * as R from './result.ts'
import type { Option } from './option.ts'
import { handle, operation } from './handler.ts'
import { order } from './widening.ts'

export const Price: unique symbol = Symbol('Price')
export const Http: unique symbol = Symbol('Http')
export type LookupError = 'BadCount' | 'Unavailable'

export const price = operation<string, number>()(Price, 'price')
export const http = operation<string, R.Result<number, LookupError>>()(
  Http,
  'http',
)

export const cost = (valid: { item: string; count: number }) =>
  P.gen(function* () {
    return (yield* price(valid.item)) * valid.count
  })

// The order block is the one in widening.ts, unchanged.
export const total = (
  name: Option<string>,
  quantity: R.Result<number, 'BadCount'>,
) =>
  P.gen(function* () {
    return yield* cost(yield* order(name, quantity))
  })

export const fixed = (each: number) => handle(price, () => P.succeed(each))

/** Asks HTTP and passes on every error that its response type allows. */
export const online = handle(price, (item) =>
  P.gen(function* () {
    return yield* yield* http(item)
  }),
)

/** Asks HTTP and reports every lookup failure as unavailable. */
export const classified = handle(price, (item) =>
  P.gen(function* () {
    const response = yield* http(item)
    if (response._tag === 'Failure') return yield* R.fail('Unavailable')
    return response.value
  }),
)
