import * as O from "./option.ts";
import * as R from "./result.ts";

const itemName = (raw: string | undefined) =>
  O.gen(function* () {
    const input = raw === undefined ? O.none() : O.some(raw);
    const text = yield* input;
    const name = text.trim();
    if (name.length === 0) return yield* O.none();
    return name;
  });

const requireItem = R.fromOption(() => "MissingItem" as const);

const parseCount = (raw: string) => {
  const n = Number(raw);
  return Number.isSafeInteger(n) && n > 0 ? R.succeed(n) : R.fail("BadCount");
};

export const parseOrder = (raw: string | undefined, quantity: string) =>
  R.gen(function* () {
    const item = yield* requireItem(itemName(raw));
    const count = yield* parseCount(quantity);
    return { item, count };
  });
