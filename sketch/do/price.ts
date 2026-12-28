import * as P from "./program.ts";
import * as R from "./result.ts";
import type { Option } from "./option.ts";
import { handle, operation } from "./handler.ts";
import { order } from "./widening.ts";

export const Price: unique symbol = Symbol("Price");
export const Http: unique symbol = Symbol("Http");
export type LookupError = "BadCount" | "Unavailable";

const makePrice = operation<string, number>();
const makeHttp = operation<string, R.Result<number, LookupError>>();

/** Ask for a unit price by item name. */
export const price = makePrice(Price, "price");
/** Request a price from a service that may return a lookup error. */
export const http = makeHttp(Http, "http");

export const cost = (valid: { item: string; count: number }) =>
  P.gen(function* () {
    return (yield* price(valid.item)) * valid.count;
  });

// The order block is the one in widening.ts, unchanged.
export const total = (
  name: Option<string>,
  quantity: R.Result<number, "BadCount">,
) =>
  P.gen(function* () {
    const valid = yield* order(name, quantity);
    return yield* cost(valid);
  });

export const fixed = (each: number) => handle(price, () => P.succeed(each));

/** Asks HTTP and passes on every error that its response type allows. */
export const online = handle(price, item =>
  P.gen(function* () {
    const response = yield* http(item);
    return yield* response;
  }),
);

/** Asks HTTP and reports every lookup failure as unavailable. */
export const classified = handle(price, item =>
  P.gen(function* () {
    const response = yield* http(item);
    if (response._tag === "Failure") return yield* R.fail("Unavailable");
    return response.value;
  }),
);
