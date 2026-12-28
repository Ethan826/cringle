// Removing an effect from a type needs evidence that the handler covers all of
// it. A handler matches one key or one tag at run time, so its type must stand
// for exactly one value.

type IsUnion<T, All = T> = T extends unknown
  ? [All] extends [T]
    ? false
    : true
  : never;

// A record needs a property for a literal key. For string, symbol, or a pattern
// such as `Read:${string}`, it has an index signature, which {} satisfies.
type IsOpen<T extends string | symbol> =
  {} extends Record<T, unknown> ? true : false;

/**
 * T if it is one string literal or one unique symbol, and never otherwise. A
 * number does not count, since any number may enter a numeric enum member.
 */
export type Single<T> = [T] extends [string | symbol]
  ? IsOpen<T> extends true
    ? never
    : IsUnion<T> extends true
      ? never
      : T
  : never;

/** Accepts anything if T is single, and nothing otherwise. */
export type IfSingle<T> = [Single<T>] extends [never] ? never : unknown;
