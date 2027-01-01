import * as R from "../../src/result.ts";
import * as O from "../../src/option.ts";
import { pipe } from "../../src/pipe.ts";
declare const both: {
  readonly _tag: "Success" | "Failure";
  readonly value: number;
  readonly error: string;
};
declare const extra: {
  readonly _tag: "Failure";
  readonly error: "bad";
  readonly value: 7;
};
declare const plain: R.Result<number, "E">;
declare const union: R.Result<number, "E"> | R.Result<string, "F">;
declare const option: O.Option<number> | O.Option<string>;
export const b1 = pipe(
  both,
  R.map(n => n),
);
export const b2 = pipe(
  extra,
  R.map(n => n),
);
export const b3 = R.isSuccess(both) ? both.value : both.error;
export const b4 = R.isSuccess(plain) ? plain.value : plain.error;
export const b5 = R.isFailure(union) ? union.error : union.value;
export const b6 = O.isSome(option) ? option.value : option;
export const b7 = O.isNone(option) ? option : option.value;
export const b8 = [union].filter(R.isSuccess);
