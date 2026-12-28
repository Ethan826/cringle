import type { Kind, TypeLambda } from "./core.ts";
import * as O from "./option.ts";
import * as R from "./result.ts";
import { pipe } from "./pipe.ts";

type Equal<X, Y> =
  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2
    ? true
    : false;
type Expect<T extends true> = T;
type Fits<X, Y> = [X] extends [Y] ? true : false;

type Abstract<I, O2, O1, A> = Kind<TypeLambda, I, O2, O1, A>;
type Wide = Abstract<string, string, string, string>;
type Input = Abstract<"tea", string, string, string>;
type Output2 = Abstract<string, "tea", string, string>;
type Output1 = Abstract<string, string, "tea", string>;
type Target = Abstract<string, string, string, "tea">;
type Variance = Expect<
  Equal<
    [
      Fits<Wide, Input>,
      Fits<Input, Wide>,
      Fits<Wide, Output2>,
      Fits<Output2, Wide>,
      Fits<Wide, Output1>,
      Fits<Output1, Wide>,
      Fits<Wide, Target>,
      Fits<Target, Wide>,
    ],
    [true, false, false, true, false, true, false, false]
  >
>;

interface Local extends TypeLambda {
  readonly type: readonly [
    this["In"],
    this["Out2"],
    this["Out1"],
    this["Target"],
  ];
}
type Slots = Expect<Equal<Kind<Local, 1, 2, 3, 4>, readonly [1, 2, 3, 4]>>;
type Option = Expect<
  Equal<Kind<O.Lambda, unknown, never, never, number>, O.Option<number>>
>;
type Result = Expect<
  Equal<
    Kind<R.Lambda, unknown, never, "error", string>,
    R.Result<string, "error">
  >
>;

declare const fn: R.Result<(x: number) => string, "function">;
declare const arg: R.Result<number, "argument">;
const applied = pipe(fn, R.monad.ap(arg));
type BothErrors = Expect<
  Equal<typeof applied, R.Result<string, "function" | "argument">>
>;
const chained = pipe(
  arg,
  R.monad.flatMap((n: number) =>
    n > 0 ? R.succeed(String(n)) : R.fail("negative"),
  ),
);
type Chained = Expect<
  Equal<typeof chained, R.Result<string, "argument" | "negative">>
>;
const mapped = pipe(
  O.monad.of(3),
  O.monad.map((x: number) => String(x)),
);
type Present = Expect<Equal<typeof mapped, O.Option<string>>>;

// A local instance using every slot exposes reversed inputs or dropped outputs.
declare const local: import("./type-classes.ts").Monad<Local>;
declare const source: Kind<Local, { user: string }, "read", "missing", number>;
declare const next: (
  value: number,
) => Kind<Local, { token: string }, "write", "denied", string>;
const combined = pipe(source, local.flatMap(next));
type AllSlots = Expect<
  Equal<
    typeof combined,
    Kind<
      Local,
      { token: string } & { user: string },
      "read" | "write",
      "missing" | "denied",
      string
    >
  >
>;
