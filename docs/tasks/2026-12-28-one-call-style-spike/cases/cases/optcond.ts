import * as O from "../../src/option.ts";
import { pipe } from "../../src/pipe.ts";
declare const o: O.Option<number>;
declare const c: boolean;
type Shape = { kind: "circle"; r: number } | { kind: "square"; side: number };
export const k1 = pipe(
  o,
  O.flatMap(c ? n => O.some(n) : n => O.some(String(n))),
);
const a = (n: number) => O.some(n),
  b = (n: number) => O.some("x");
export const k2 = pipe(o, O.flatMap(c ? a : b));
export const k3 = (): O.Option<Shape> =>
  pipe(
    o,
    O.flatMap(n => (n > 1 ? O.some({ kind: "circle", r: n }) : O.none())),
  );
export const k4 = pipe(
  o,
  O.flatMap(n => (n > 1 ? O.some({ kind: "a", n }) : O.some([n]))),
);
export const k5 = pipe(
  o,
  O.flatMap((): never => {
    throw 1;
  }),
);
