import * as O from "../../src/option.ts";
import * as R from "../../src/result.ts";
import { pipe } from "../../src/pipe.ts";
type Shape = { kind: "circle"; r: number } | { kind: "square"; side: number };
declare const r: R.Result<number, { _tag: "First" }>;
declare const find: (n: number) => O.Option<string>;
declare const c: boolean;
declare const u: R.Result<number, "a"> | R.Result<string, "b">;
export const two = pipe(
  r,
  R.flatMap(n =>
    n > 9
      ? R.fail({ _tag: "Big", n })
      : n < 0
        ? R.fail({ _tag: "Neg", n })
        : R.succeed(n),
  ),
);
export const block = pipe(
  r,
  R.flatMap(n => {
    if (n > 9) return R.fail({ _tag: "Big", n });
    if (n < 0) return R.fail({ _tag: "Neg", why: ["x"] });
    return R.succeed(n);
  }),
);
export const saved = R.flatMap((n: number) =>
  n > 9 ? R.fail({ _tag: "Big", n }) : R.succeed(n),
);
export const savedUsed = pipe(r, saved);
export const savedCalled = saved(r);
export const savedOpt = R.flatMap((n: number) =>
  pipe(
    find(n),
    R.fromOption(() => ({ _tag: "Missing", n })),
  ),
);
export const savedOptUsed = pipe(r, savedOpt);
export const both = (): R.Result<
  Shape,
  { _tag: "First" } | { _tag: "Big"; n: number }
> =>
  pipe(
    r,
    R.flatMap(n =>
      n > 9 ? R.fail({ _tag: "Big", n }) : R.succeed({ kind: "circle", r: n }),
    ),
  );
export const union = pipe(
  u,
  R.flatMap(v => (c ? R.fail({ _tag: "Odd", v }) : R.succeed([v]))),
);
export const cond = pipe(
  r,
  R.flatMap(c ? n => R.fail({ _tag: "A", n }) : n => R.fail({ _tag: "B", n })),
);
export const chain = pipe(
  r,
  R.flatMap(n => R.succeed(String(n))),
  R.flatMap(s => (s ? R.succeed(s.length) : R.fail({ _tag: "Empty" }))),
  R.map(n => n + 1),
  R.mapError(e => ({ _tag: "Outer", inner: e })),
);
export const onlyFail = pipe(
  r,
  R.flatMap(n => R.fail({ _tag: "Always", n })),
);
export const throws = pipe(
  r,
  R.flatMap((): never => {
    throw 1;
  }),
);
export const later = Promise.resolve(r).then(
  R.flatMap(n => (n ? R.succeed(n) : R.fail({ _tag: "Zero" }))),
);
export const wrong = pipe(
  r,
  R.flatMap(n => n + 1),
);
export const wrongIn = pipe(
  r,
  R.flatMap((s: string) => R.succeed(s)),
);
