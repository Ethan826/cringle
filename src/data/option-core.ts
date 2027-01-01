/**
 * The absent case of an option. Every call of `none` returns the same frozen
 * object. An absent option written by hand is a different object.
 */
type None = { readonly _tag: "None" };

/**
 * The present case of an option, holding `value`. An option that `some`
 * returns is frozen, but the value inside it is left as it was given.
 */
type Some<A> = { readonly _tag: "Some"; readonly value: A };

/**
 * A value of type `A` that may be absent. Make one with `none`, `some` or
 * `fromNullishOr`, and read it with `isNone`, `isSome` or `match`. Any value
 * can be present, including `undefined`, `null` and another option.
 *
 * A union of options is the type that TypeScript gives an expression that
 * can make more than one kind of option. A function that returns
 * `some("many")` in one branch and `some(n)` in the other, with no
 * annotation, has the type `Option<string> | Option<number>`. The functions
 * here accept such a union and treat it as `Option<string | number>`.
 */
export type Option<A> = None | Some<A>;

/**
 * The type that every option fits, a union of options too. A function that
 * takes the whole type of an option as `O extends AnyOption` reads its value
 * type with `ValueOf`.
 */
export type AnyOption = Option<unknown>;

/**
 * The value type of an option: the union of the value types of every present
 * option in `O`. It is `never` for an option that is always absent. A
 * `value` field counts only where the tag of its member can be `"Some"`.
 */
export type ValueOf<O> = O extends {
  readonly _tag: infer T;
  readonly value: infer A;
}
  ? "Some" extends T
    ? A
    : T extends "Some"
      ? A
      : never
  : never;

/**
 * The absent option that `none` returns. It is frozen because every caller
 * shares it.
 */
const absent: None = /* @__PURE__ */ Object.freeze({ _tag: "None" });

/**
 * An absent option. Each call returns the same frozen object. Its type is
 * `Option<never>`, which fits an option of any type, unless a type is
 * written, as in `none<number>()`.
 */
export const none = <A = never>(): Option<A> => absent;

/**
 * A present option that holds `value`, whatever it is: `undefined`, `null`,
 * `NaN`, a function or another option are kept as given. The option is
 * frozen one level deep, so an object inside it stays writable. A literal
 * widens, so `some(1)` has the type `Option<number>`.
 */
export const some = <A>(value: A): Option<A> =>
  Object.freeze({ _tag: "Some", value });

/**
 * True for an absent option, and narrows the option to that case. It takes a
 * union of options too, and narrows it in both branches.
 */
export const isNone = <O extends AnyOption>(option: O): option is O & None =>
  option._tag === "None";

/**
 * True for a present option, and narrows it so that `value` can be read. It
 * takes a union of options too, and then `value` has the union of their
 * value types.
 */
export const isSome = <O extends AnyOption>(
  option: O,
): option is O & Some<ValueOf<O>> => option._tag === "Some";

/**
 * An option that is absent for `null` and `undefined`, and that otherwise
 * holds `value` unchanged. `0`, `""`, `false` and `NaN` are present.
 */
export const fromNullishOr = <A>(value: A): Option<NonNullable<A>> =>
  value === null || value === undefined ? none() : some(value);
