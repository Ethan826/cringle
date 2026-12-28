import * as A from './async.ts'
import * as P from './program.ts'
import type { Failure, Result } from './result.ts'
import { classified, cost, http, type LookupError } from './price.ts'
import { handle } from './handler.ts'

type Equal<X, Y> =
  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2
    ? true
    : false
type Expect<T extends true> = T

declare const fetchPrice: (
  item: string,
  signal: AbortSignal,
) => Promise<Result<number, LookupError>>

const get = handle(http, (item) => A.wait((signal) => fetchPrice(item, signal)))
const pending = classified(cost({ item: 'tea', count: 3 }))
const program = get(pending)
type Open = Expect<
  Equal<typeof program, P.Program<number, A.Async | Failure<'Unavailable'>>>
>
const result = A.run(program)
type Closed = Expect<
  Equal<typeof result, Promise<A.Exit<number, Failure<'Unavailable'>>>>
>
type CannotRunSync = Expect<
  Equal<
    typeof program extends Parameters<typeof P.run>[0] ? true : false,
    false
  >
>
type NeedsHttp = Expect<
  Equal<
    typeof pending extends Parameters<typeof A.run>[0] ? true : false,
    false
  >
>
const justAsync = A.run(A.wait(async () => 1))
type NoStops = Expect<Equal<typeof justAsync, Promise<A.Exit<number, never>>>>
const pair = A.both(program, P.succeed('ok'))
type Pair = Expect<
  Equal<
    typeof pair,
    Promise<[A.Exit<number, Failure<'Unavailable'>>, A.Exit<string, never>]>
  >
>
