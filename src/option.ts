/**
 * The absent case of an option. Every absent option is the one frozen object
 * that `none` returns.
 */
type None = { readonly _tag: "None" };

/**
 * The present case of an option, holding `value`. The object is frozen, but
 * the value inside it is left as it was given.
 */
type Some<A> = { readonly _tag: "Some"; readonly value: A };

/**
 * A value of type `A` that may be absent. Make one with `none`, `some` or
 * `fromNullishOr`, and read it with `isNone`, `isSome` or `match`. Any value
 * can be present, including `undefined`, `null` and another option.
 */
export type Option<A> = None | Some<A>;

/**
 * The two cases that `match` chooses between. `onNone` takes nothing, and
 * `onSome` takes the present value. Their results may differ in type.
 */
type Cases<A, B, C> = {
  readonly onNone: () => B;
  readonly onSome: (value: A) => C;
};

/** The one absent option. It is frozen because every caller shares it. */
const absent: None = Object.freeze({ _tag: "None" });

/**
 * An absent option. Each call returns the same frozen object, typed
 * `Option<never>` so that it fits an option of any type.
 */
export const none = (): Option<never> => absent;

/**
 * A present option that holds `value`, whatever it is: `undefined`, `null`,
 * `NaN`, a function or another option are kept as given. The option is
 * frozen one level deep, so an object inside it stays writable.
 */
export const some = <A>(value: A): Option<A> =>
  Object.freeze({ _tag: "Some", value });

/** True for an absent option, and narrows the option to that case. */
export const isNone = <A>(option: Option<A>): option is None =>
  option._tag === "None";

/** True for a present option, and narrows it so that `value` can be read. */
export const isSome = <A>(option: Option<A>): option is Some<A> =>
  option._tag === "Some";

/**
 * An option that is absent for `null` and `undefined`, and that otherwise
 * holds `value` unchanged. `0`, `""`, `false` and `NaN` are present.
 */
export const fromNullishOr = <A>(value: A): Option<NonNullable<A>> =>
  value === null || value === undefined ? none() : some(value);

/**
 * `match` with both arguments. Reads and calls only the case that applies,
 * once, so the other case is never read.
 */
const matchWith = <A, B, C>(option: Option<A>, cases: Cases<A, B, C>): B | C =>
  isSome(option) ? cases.onSome(option.value) : cases.onNone();

/** `map` with both arguments. Never calls `change` on an absent option. */
const mapWith = <A, B>(
  option: Option<A>,
  change: (value: A) => B,
): Option<B> => (isSome(option) ? some(change(option.value)) : none());

/** `flatMap` with both arguments. Never calls `next` on an absent option. */
const flatMapWith = <A, B>(
  option: Option<A>,
  next: (value: A) => Option<B>,
): Option<B> => (isSome(option) ? next(option.value) : none());

/**
 * Takes the cases and returns a function that matches an option, for use
 * in a pipe. Making that function reads and calls neither case.
 */
export function match<A, B, C = B>(
  cases: Cases<A, B, C>,
): (option: Option<A>) => B | C;
/**
 * Calls `onSome` with the value of a present option, or `onNone` for an
 * absent one, and returns its result unchanged. The other case is neither
 * read nor called, and an error that a case throws passes through as it is.
 */
export function match<A, B, C = B>(
  option: Option<A>,
  cases: Cases<A, B, C>,
): B | C;
export function match<A, B, C>(
  ...args: [Cases<A, B, C>] | [Option<A>, Cases<A, B, C>]
) {
  if (args.length === 2) return matchWith(...args);
  const [cases] = args;
  return (option: Option<A>) => matchWith(option, cases);
}

/**
 * Takes `change` and returns a function that maps an option, for use in a
 * pipe. Making that function calls nothing.
 */
export function map<A, B>(
  change: (value: A) => B,
): (option: Option<A>) => Option<B>;
/**
 * An option holding `change` of the present value, or an absent option.
 * `change` runs once, with the value alone, and never for an absent option.
 * Its result is kept as it is, so an option that it returns is nested, not
 * flattened. An error that it throws passes through as it is.
 */
export function map<A, B>(
  option: Option<A>,
  change: (value: A) => B,
): Option<B>;
export function map<A, B>(
  ...args: [(value: A) => B] | [Option<A>, (value: A) => B]
) {
  if (args.length === 2) return mapWith(...args);
  const [change] = args;
  return (option: Option<A>) => mapWith(option, change);
}

/**
 * Takes `next` and returns a function that runs it on an option, for use
 * in a pipe. Making that function calls nothing.
 */
export function flatMap<A, B>(
  next: (value: A) => Option<B>,
): (option: Option<A>) => Option<B>;
/**
 * The option that `next` returns for the present value, or an absent
 * option. `next` runs once, with the value alone, and never for an absent
 * option. An error that it throws passes through as it is.
 */
export function flatMap<A, B>(
  option: Option<A>,
  next: (value: A) => Option<B>,
): Option<B>;
export function flatMap<A, B>(
  ...args: [(value: A) => Option<B>] | [Option<A>, (value: A) => Option<B>]
) {
  if (args.length === 2) return flatMapWith(...args);
  const [next] = args;
  return (option: Option<A>) => flatMapWith(option, next);
}
