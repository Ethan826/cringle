import * as O from "../../src/option.ts";
import * as R from "../../src/result.ts";
import { pipe } from "../../src/pipe.ts";
declare const o: O.Option<number>;
declare const u: O.Option<number> | O.Option<string>;
declare const r: R.Result<number, "a">;
declare const w: R.Result<number, "a"> | R.Result<string, "b">;
export const s1 = O.flatMap((n: number) => (n > 1 ? O.some(n) : O.none()));
export const s1c = s1(o);
export const s1p = pipe(o, s1);
export const s2 = O.flatMap((v: number | string) => O.some([v]));
export const s2c = s2(u);
export const s2p = pipe(u, s2);
export const s3 = R.mapError((e: string) => ({ _tag: "Out", e }));
export const s3c = s3(r);
export const s3p = pipe(w, s3);
export const s4 = R.mapError((e: "a" | "b") => e.length);
export const s4c = s4(w);
export const s4p = pipe(r, s4);
export const s5 = O.flatMap((n: number) =>
  n > 1 ? O.some("many") : O.some(n),
);
export const s5c = s5(o);
export const g1 = <A>(f: (a: A) => O.Option<A>) => O.flatMap(f);
export const g2 = <E>(f: (e: E) => string) => R.mapError(f);
export const g1c = g1((n: number) => O.some(n))(o);
export const g2c = g2((e: "a") => e)(r);
export const m1 = O.map((n: number) => n + 1);
export const m1c = m1(o);
export const m1p = pipe(o, m1);
export const m2 = R.map((n: number) => n + 1);
export const m2c = m2(r);
export const m2p = pipe(r, m2);
export const f1 = R.flatMap((n: number) =>
  n > 1 ? R.fail("big") : R.succeed(n),
);
export const f1c = f1(r);
export const f1p = pipe(r, f1);
export const h1 = O.match({ onNone: () => 0, onSome: (n: number) => n });
export const h1c = h1(o);
export const h1p = pipe(o, h1);
export const h2 = R.match({
  onFailure: (e: string) => e.length,
  onSuccess: (n: number) => n,
});
export const h2c = h2(r);
export const h2p = pipe(r, h2);
export const g3 = <A, B>(f: (a: A) => B) => O.map(f);
export const g4 = <A, B>(f: (a: A) => B) => R.map(f);
export const g5 = <A, B>(f: (a: A) => R.Result<B, "f">) => R.flatMap(f);
export const g3c = g3((n: number) => [n])(o);
export const g4c = g4((n: number) => [n])(r);
export const g5c = g5((n: number) => R.succeed([n]))(r);
export const bad1 = pipe(O.some("x"), s1);
export const bad2 = s4(R.fail("zzz"));
