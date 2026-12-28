import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import { order as mixed } from "./widening.ts";
import {
  Option as O,
  Result as R,
  replace,
  type Kind,
  type TypeLambda,
  type Functor,
} from "./core.ts";
import { parseOrder } from "./order.ts";

type Equal<X, Y> =
  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2
    ? true
    : false;
type Expect<T extends true> = T;
const order = parseOrder("tea", "3");
type Order = Expect<
  Equal<
    typeof order,
    R.Result<{ item: string; count: number }, "MissingItem" | "BadCount">
  >
>;
const empty = R.gen(function* () {
  return 1;
});
type Empty = Expect<Equal<typeof empty, R.Result<number, never>>>;
const option = O.gen(function* () {
  const n = yield* O.some(42);
  return n.toFixed();
});
type Text = Expect<Equal<typeof option, O.Option<string>>>;
const replaceResult = replace(R.functor);
const unit = pipe(order, replaceResult(true));
type Kept = Expect<
  Equal<typeof unit, R.Result<boolean, "MissingItem" | "BadCount">>
>;
const replaceOption = replace(O.functor);
const changed = pipe(option, replaceOption(0));
type Changed = Expect<Equal<typeof changed, O.Option<number>>>;

// A local instance needs no declaration merging.
interface ListF extends TypeLambda {
  readonly type: ReadonlyArray<this["Target"]>;
}
const lists: Functor<ListF> = { map: f => xs => xs.map(f) };
const replaceList = replace(lists);
const flags = pipe([1, 2], replaceList(true));
type List = Expect<
  Equal<typeof flags, Kind<ListF, unknown, never, never, boolean>>
>;

// @ts-expect-error branching lists cannot supply steps
R.gen(function* () {
  return yield* [1, 2];
});
// @ts-expect-error absence needs an explicit error
R.gen(function* () {
  return yield* O.none();
});
// @ts-expect-error errors cannot silently disappear
O.gen(function* () {
  return yield* R.fail("bad");
});
R.gen(function* () {
  // @ts-expect-error the delegated success is a number
  const wrong: string = yield* R.succeed(1);
  return wrong;
});
// @ts-expect-error cannot drop a failure
const narrow: R.Result<unknown, "BadCount"> = order;

// No error for this misuse of a hypothetical callback API, even in strict mode.
type Resume<A> = (a: A) => void;
const twice = (resume: Resume<number>) => {
  const alias = resume;
  resume(1);
  alias(2);
};
const converted = pipe(
  option,
  R.fromOption(() => "Missing" as const),
);
type Converted = Expect<Equal<typeof converted, R.Result<string, "Missing">>>;

const opt: P.Program<number, O.None> = O.some(1);
const res: P.Program<number, R.Failure<"BadCount">> = R.fail("BadCount");
const mixedOrder = mixed(O.some("tea"), R.succeed(2));
type Stops = O.None | R.Failure<"BadCount">;
type Mixed = Expect<
  Equal<typeof mixedOrder, P.Program<{ item: string; count: number }, Stops>>
>;
const mapped = pipe(
  O.some(1),
  P.map((x: number) => x.toString()),
);
type Mapped = Expect<Equal<typeof mapped, P.Program<string, O.None>>>;
const nested = P.gen(function* () {
  return O.none();
});
type Nested = Expect<Equal<typeof nested, P.Program<O.Option<never>, never>>>;
// @ts-expect-error absence remains outstanding
const onlyFailure: P.Program<unknown, R.Failure<"BadCount">> = mixedOrder;
// @ts-expect-error ordinary arrays do not implement the step protocol
P.gen(function* () {
  return yield* [1, 2];
});
function withLookup(price: P.Program<number, P.Request>) {
  const total = P.gen(function* () {
    const { count } = yield* mixedOrder;
    return count * (yield* price);
  });
  type Open = Expect<Equal<typeof total, P.Program<number, Stops | P.Request>>>;
  // @ts-expect-error the stop-only runner cannot answer price
  P.run(total);
}
