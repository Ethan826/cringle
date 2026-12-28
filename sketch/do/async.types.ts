import * as A from "./async.ts";
import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import { fail, type Failure, type Result } from "./result.ts";
import { classified, cost, http, type LookupError } from "./price.ts";
import { handle } from "./handler.ts";

type Equal<X, Y> =
  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2
    ? true
    : false;
type Expect<T extends true> = T;

declare const fetchPrice: (
  item: string,
  signal: AbortSignal,
) => Promise<Result<number, LookupError>>;

const get = handle(http, item => A.wait(signal => fetchPrice(item, signal)));
const pending = classified(cost({ item: "tea", count: 3 }));
const program = get(pending);
type Open = Expect<
  Equal<typeof program, P.Program<number, A.Async | Failure<"Unavailable">>>
>;
const result = A.run(program);
type Closed = Expect<
  Equal<typeof result, Promise<A.Exit<number, Failure<"Unavailable">>>>
>;
type CannotRunSync = Expect<
  Equal<
    typeof program extends Parameters<typeof P.run>[0] ? true : false,
    false
  >
>;
type NeedsHttp = Expect<
  Equal<
    typeof pending extends Parameters<typeof A.run>[0] ? true : false,
    false
  >
>;
const justAsync = A.run(A.wait(async () => 1));
type NoStops = Expect<Equal<typeof justAsync, Promise<A.Exit<number, never>>>>;
const pair = A.both(program, P.succeed("ok"));
type Pair = Expect<
  Equal<
    typeof pair,
    Promise<[A.Exit<number, Failure<"Unavailable">>, A.Exit<string, never>]>
  >
>;

const scoped = A.scoped(function* () {
  return yield* pipe(program, A.ensuring(A.wait(async () => {})));
});
type Scoped = Expect<Equal<typeof scoped, typeof program>>;
const needsHandler = A.scoped(function* () {
  yield* pipe(P.succeed(1), A.ensuring(pending));
});
type StillOpen = Expect<
  Equal<
    typeof needsHandler extends Parameters<typeof A.run>[0] ? true : false,
    false
  >
>;

type PrivateFinalizer = Expect<
  Equal<"finalizer" extends keyof typeof A ? true : false, false>
>;
const combined = pipe(program, A.ensuring(fail("cleanup")));
type Combined = Expect<
  Equal<
    typeof combined,
    P.Program<number, A.Async | Failure<"Unavailable"> | Failure<"cleanup">>
  >
>;
