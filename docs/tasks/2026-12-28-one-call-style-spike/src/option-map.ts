import {
  type AnyOption,
  isNone,
  isSome,
  none,
  type Option,
  some,
  type ValueOf,
} from "./option-core.ts";
import { needFunction, needSubject, wrongSubject } from "./arguments.ts";
export function map<O extends AnyOption, B>(
  change: (value: ValueOf<O>) => B,
): (option: O) => Option<B>;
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
export function flatMap<
  O extends AnyOption,
  B = never,
  N extends AnyOption = Option<B>,
>(
  next: (value: ValueOf<O>) => N | Option<B>,
): (option: O) => Option<B | ValueOf<N>>;
export function flatMap<
  O extends AnyOption,
  G extends (value: ValueOf<O>) => AnyOption,
>(next: G): (option: O) => Option<ValueOf<ReturnType<G>>>;
export function flatMap<A, B = never, N extends AnyOption = Option<B>>(
  next: (value: A) => N | Option<B>,
): (option: Option<A>) => Option<B | ValueOf<N>>;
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
