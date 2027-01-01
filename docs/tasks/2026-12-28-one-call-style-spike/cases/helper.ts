import * as O from "../../src/option.ts";
import * as R from "../../src/result.ts";
import { pipe } from "../../src/pipe.ts";
type A = { _tag: "A" };
type B = { _tag: "B" };
declare const u: R.Result<number, A> | R.Result<string, B>;
declare const o: O.Option<number> | O.Option<string>;
export const mapR = <Q extends R.AnyResult, X>(
  q: Q,
  f: (v: R.ValueOf<Q>) => X,
) => pipe(q, R.map(f));
export const mapO = <Q extends O.AnyOption, X>(
  q: Q,
  f: (v: O.ValueOf<Q>) => X,
) => pipe(q, O.map(f));
export const inline = <Q extends R.AnyResult>(q: Q) =>
  pipe(
    q,
    R.map(v => [v]),
  );
export const inlineO = <Q extends O.AnyOption>(q: Q) =>
  pipe(
    q,
    O.map(v => [v]),
  );
export const orElse = <Q extends R.AnyResult, X>(
  q: Q,
  x: X,
): R.ValueOf<Q> | X => (R.isSuccess(q) ? q.value : x);
export const chain = <Q extends R.AnyResult, X>(
  q: Q,
  f: (v: R.ValueOf<Q>) => R.Result<X, "new">,
) => pipe(q, R.flatMap(f));
export const usedR = mapR(u, v => [v]);
export const usedInline = inline(u);
export const usedO = mapO(o, v => [v]);
export const usedChain = chain(u, v => R.succeed([v]));
export const point = R.map(String);
export const pointUsed = pipe(u, R.map(String));
export const pointCalled = point(u);
export const orNone = <Q extends O.AnyOption, X>(
  q: Q,
  x: X,
): O.ValueOf<Q> | X => (O.isSome(q) ? q.value : x);
export const errOr = <Q extends R.AnyResult, X>(
  q: Q,
  x: X,
): R.ErrorOf<Q> | X => (R.isFailure(q) ? q.error : x);
export const mapErr = <Q extends R.AnyResult, X>(
  q: Q,
  f: (e: R.ErrorOf<Q>) => X,
) => pipe(q, R.mapError(f));
export const usedErr = mapErr(u, e => ({ _tag: "Outer", e }));
export const chainO = <Q extends O.AnyOption, X>(
  q: Q,
  f: (v: O.ValueOf<Q>) => O.Option<X>,
) => pipe(q, O.flatMap(f));
export const usedChainO = chainO(o, v => O.some([v]));
export const narrowed = R.isSuccess(u) ? u.value : u.error;
export const list = [u, u].filter(R.isSuccess).map(s => s.value);
const plain = (r: R.Result<number, "e">) => {
  if (R.isFailure(r)) return r.error;
  return r.value;
};
export const plainUsed = plain(R.succeed(1));
export const foldR = <Q extends R.AnyResult, X>(q: Q, x: X) =>
  pipe(q, R.match({ onFailure: () => x, onSuccess: v => v }));
export const usedFold = foldR(u, true);
export const foldO = <Q extends O.AnyOption, X>(q: Q, x: X) =>
  pipe(q, O.match({ onNone: () => x, onSome: v => v }));
export const usedFoldO = foldO(o, true);
export const savedMatch = R.match({
  onFailure: (e: string) => e.length,
  onSuccess: (n: number) => n,
});
export const loose = R.match({ onFailure: String, onSuccess: String });
export const usedLoose = pipe(
  u,
  R.match({ onFailure: String, onSuccess: String }),
);
export const direct = R.map(R.succeed(1), (n: number) => n);
