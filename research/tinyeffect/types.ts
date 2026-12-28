import { effect, effected, error } from "tinyeffect";
const price = effect("price")<[string], number>;
const fail = error("bad");
const total = effected(function* () {
  const each = yield* price("tea");
  if (each < 0) return yield* fail();
  return each * 3;
});
const priced = total.resume("price", () => 4);
const value: number = priced.catch("bad", () => 0).runSync();
// @ts-expect-error unhandled failure
priced.runSync();
// @ts-expect-error wrong price
total.resume("price", () => "4");
// @ts-expect-error failure cannot resume
total.handle("error:bad", ({ resume }) => resume());
