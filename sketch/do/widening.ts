import * as O from "./option.ts";
import * as R from "./result.ts";
import * as P from "./program.ts";

export const order = (
  name: O.Option<string>,
  quantity: R.Result<number, "BadCount">,
) =>
  P.gen(function* () {
    const item = yield* name;
    const count = yield* quantity;
    return { item, count };
  });
