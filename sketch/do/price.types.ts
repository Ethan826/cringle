import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import * as R from "./result.ts";
import type { None } from "./option.ts";
import { some } from "./option.ts";
import { handle, operation } from "./handler.ts";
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
} from "./price.ts";

type Equal<X, Y> =
  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2
    ? true
    : false;
type Expect<T extends true> = T;
type Signals<X> = X extends P.Program<unknown, infer S> ? S : never;
type Asks = P.Request<typeof Price, string, number>;
type AsksHttp = P.Request<typeof Http, string, R.Result<number, LookupError>>;

// The table in the vision, for an order that passed validation.
const valid = cost({ item: "tea", count: 3 });
type Open = Expect<Equal<Signals<typeof valid>, Asks>>;
const withFixed = pipe(valid, fixed(4));
type Fixed = Expect<Equal<Signals<typeof withFixed>, never>>;
const withOnline = online(valid);
type Online = Expect<
  Equal<Signals<typeof withOnline>, AsksHttp | R.Failure<LookupError>>
>;
const withClassified = classified(valid);
type Classified = Expect<
  Equal<Signals<typeof withClassified>, AsksHttp | R.Failure<"Unavailable">>
>;

// The whole order keeps the stops of validation.
const whole = pipe(total(some("tea"), R.succeed(3)), fixed(4));
type Whole = Expect<Equal<Signals<typeof whole>, None | R.Failure<"BadCount">>>;
P.run(whole);
// @ts-expect-error price is still open
P.run(valid);
// @ts-expect-error the handler asks for HTTP, which is still open
P.run(withOnline);
// @ts-expect-error a price is a number
handle(price, () => P.succeed("4"));

// With validation included, BadCount can still come from the quantity.
// Check the value as well as the signals, before and after HTTP is answered.
const pending = total(some("tea"), R.succeed(3));
type Validation = None | R.Failure<"BadCount">;
type Validated = Expect<Equal<typeof withFixed, P.Program<number, never>>>;
const fullOnline = online(pending);
type WholeOnline = Expect<
  Equal<
    typeof fullOnline,
    P.Program<number, Validation | AsksHttp | R.Failure<LookupError>>
  >
>;
const fullClassified = classified(pending);
type WholeClassified = Expect<
  Equal<
    typeof fullClassified,
    P.Program<number, Validation | AsksHttp | R.Failure<"Unavailable">>
  >
>;
const respond = handle(http, () => P.succeed(R.fail("BadCount")));
const forwarded = respond(withOnline);
const translated = pipe(valid, classified, respond);
type Forwarded = Expect<
  Equal<typeof forwarded, P.Program<number, R.Failure<LookupError>>>
>;
type Translated = Expect<
  Equal<typeof translated, P.Program<number, R.Failure<"Unavailable">>>
>;
P.run(forwarded);
P.run(translated);

// A second operation with the same display name and the same types.
const Resale: unique symbol = Symbol("Price");
const makePrice = operation<string, number>();
const resale = makePrice(Resale, "price");
const both = P.gen(function* () {
  return (yield* price("tea")) + (yield* resale("tea"));
});
const one = pipe(both, fixed(4));
type Other = Expect<
  Equal<Signals<typeof one>, P.Request<typeof Resale, string, number>>
>;

// A clause that asks for its own operation leaves it open.
const again = pipe(valid, handle(price, price));
type Again = Expect<Equal<Signals<typeof again>, Asks>>;

// @ts-expect-error any symbol would remove unrelated operations
makePrice(Symbol("Price") as symbol, "price");
const either = Math.random() < 0.5 ? Price : Resale;
// @ts-expect-error so would a union of keys
makePrice(either, "price");
