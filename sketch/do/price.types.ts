import * as P from './program.ts'
import * as R from './result.ts'
import type { None } from './option.ts'
import { some } from './option.ts'
import { handle, operation } from './handler.ts'
import {
  Http,
  Price,
  classified,
  cost,
  fixed,
  http,
  online,
  price,
  total,
  type LookupError,
} from './price.ts'

type Equal<X, Y> =
  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2
    ? true
    : false
type Expect<T extends true> = T
type Signals<X> = X extends P.Program<unknown, infer S> ? S : never
type Asks = P.Request<typeof Price, string, number>
type AsksHttp = P.Request<typeof Http, string, R.Result<number, LookupError>>

// The table in the vision, for an order that passed validation.
const valid = cost({ item: 'tea', count: 3 })
type Open = Expect<Equal<Signals<typeof valid>, Asks>>
const withFixed = fixed(4)(valid)
type Fixed = Expect<Equal<Signals<typeof withFixed>, never>>
const withOnline = online(valid)
type Online = Expect<
  Equal<Signals<typeof withOnline>, AsksHttp | R.Failure<LookupError>>
>
const withClassified = classified(valid)
type Classified = Expect<
  Equal<Signals<typeof withClassified>, AsksHttp | R.Failure<'Unavailable'>>
>

// The whole order keeps the stops of validation.
const whole = fixed(4)(total(some('tea'), R.succeed(3)))
type Whole = Expect<
  Equal<Signals<typeof whole>, None | R.Failure<'BadCount'>>
>
P.run(whole)
// @ts-expect-error price is still open
P.run(valid)
// @ts-expect-error the handler asks for HTTP, which is still open
P.run(withOnline)
// @ts-expect-error a price is a number
handle(price, () => P.succeed('4'))

// A second operation with the same display name and the same types.
const Resale: unique symbol = Symbol('Price')
const resale = operation<string, number>()(Resale, 'price')
const both = P.gen(function* () {
  return (yield* price('tea')) + (yield* resale('tea'))
})
const one = fixed(4)(both)
type Other = Expect<
  Equal<Signals<typeof one>, P.Request<typeof Resale, string, number>>
>

// A clause that asks for its own operation leaves it open.
const again = handle(price, (item) => price(item))(valid)
type Again = Expect<Equal<Signals<typeof again>, Asks>>

// @ts-expect-error any symbol would remove unrelated operations
operation<string, number>()(Symbol('Price') as symbol, 'price')
const either = Math.random() < 0.5 ? Price : Resale
// @ts-expect-error so would a union of keys
operation<string, number>()(either, 'price')
