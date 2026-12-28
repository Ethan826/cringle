// Removing an effect from a type needs evidence that the handler covers all of
// it. A handler matches one key or one tag at run time, so its type must name
// exactly one.

type IsUnion<T, All = T> = T extends unknown
  ? [All] extends [T]
    ? false
    : true
  : never;

/** T if it is exactly one literal or unique symbol, and never otherwise. */
export type Single<T> = string extends T
  ? never
  : symbol extends T
    ? never
    : IsUnion<T> extends true
      ? never
      : T;

/** Accepts anything if T is single, and nothing otherwise. */
export type IfSingle<T> = [Single<T>] extends [never] ? never : unknown;
