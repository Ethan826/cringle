import {
  type InputOf,
  needFunction,
  needSubject,
  wrongSubject,
} from "../generic/arguments.ts";
import {
  type AnyOption,
  isNone,
  isSome,
  none,
  type Option,
  some,
  type ValueOf,
} from "./option-core.ts";

/**
 * Takes `change` and returns a step that maps an option. In a pipe,
 * TypeScript reads the input of `change` from the option, which may be a
 * union of options. The step gives an option holding `change` of the
 * present value, or an absent option. `change` runs once, with the value
 * alone, and never for an absent option. Its result is kept as it is, so an
 * option that it returns ends up inside the new option. An error that it
 * throws passes through as it is. Making the step calls nothing, and throws
 * a `TypeError` if `change` is not a function. The step throws a `TypeError`
 * for a subject that is not an option.
 *
 * If you save a step outside a pipe and `change` is generic, as in
 * `map(some)`, the type that the step returns may contain `unknown`.
 * TypeScript cannot read the input of `change` there.
 */
export function map<O extends AnyOption, B>(
  change: (value: ValueOf<O>) => B,
): (option: O) => Option<B>;
/**
 * Takes `change` with a written input type, and returns a step that maps an
 * option of that type. It behaves as the signature above.
 */
export function map<A, B>(
  change: (value: A) => B,
): (option: Option<A>) => Option<B>;
export function map<A, B>(change: (value: A) => B) {
  needFunction("map", change);
  return (option: Option<A>): Option<B> => {
    needSubject("map", "an option", option);
    return isSome(option)
      ? some(change(option.value))
      : isNone(option)
        ? none()
        : wrongSubject("map", "an option", option);
  };
}

/**
 * Takes `next` and returns a step that runs it on an option. In a pipe,
 * TypeScript reads the input of `next` from the option, which may be a union
 * of options. The step gives the option that `next` returns for the present
 * value, or an absent option. `next` runs once, with the value alone, and
 * never for an absent option. It may return a union of options, and the
 * value type takes every member into account. An error that it throws
 * passes through as it is. Making the step calls nothing, and throws a
 * `TypeError` if `next` is not a function. The step throws a `TypeError` for
 * a subject that is not an option.
 *
 * If you save a step outside a pipe and `next` is generic, as in
 * `flatMap(some)`, the type that the step returns may contain `unknown`.
 * TypeScript cannot read the input of `next` there.
 */
export function flatMap<
  O extends AnyOption,
  B = never,
  N extends AnyOption = Option<B>,
>(
  next: (value: ValueOf<O>) => N | Option<B>,
): (option: O) => Option<B | ValueOf<N>>;
/**
 * Takes `next` as a whole function type, for a `next` that TypeScript
 * cannot split into one option type, such as a choice between two
 * functions. It behaves as the signature above.
 */
export function flatMap<
  O extends AnyOption,
  G extends (value: ValueOf<O>) => AnyOption,
>(next: G): (option: O) => Option<ValueOf<ReturnType<G>>>;
/**
 * Takes `next` with a written input type, and returns a step that runs it on
 * an option of that type. It behaves as the first signature.
 */
export function flatMap<A, B = never, N extends AnyOption = Option<B>>(
  next: (value: A) => N | Option<B>,
): (option: Option<A>) => Option<B | ValueOf<N>>;
/**
 * Takes `next` with a written input type as a whole function type, such as
 * a choice between two functions that return different options, and returns
 * a step that runs it on an option of that type. It behaves as the first
 * signature.
 */
export function flatMap<G extends (value: never) => AnyOption>(
  next: G,
): (option: Option<InputOf<G>>) => Option<ValueOf<ReturnType<G>>>;
export function flatMap<A, B>(next: (value: A) => Option<B>) {
  needFunction("flatMap", next);
  return (option: Option<A>): Option<B> => {
    needSubject("flatMap", "an option", option);
    return isSome(option)
      ? next(option.value)
      : isNone(option)
        ? none()
        : wrongSubject("flatMap", "an option", option);
  };
}
