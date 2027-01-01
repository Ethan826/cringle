import {
  type AnyOption,
  isNone,
  isSome,
  type Option,
  type ValueOf,
} from "./option-core.ts";
import { needCase, needCases, needSubject, wrongSubject } from "./arguments.ts";
export {
  fromNullishOr,
  isNone,
  isSome,
  none,
  type Option,
  some,
} from "./option-core.ts";
export type { AnyOption, ValueOf } from "./option-core.ts";
export { flatMap, map } from "./option-map.ts";
type Cases<A, B, C> = {
  readonly onNone: () => B;
  readonly onSome: (value: A) => C;
};
export function match<O extends AnyOption, B, C = B>(
  cases: Cases<ValueOf<O>, B, C>,
): (option: O) => B | C;
export function match<A, B, C = B>(
  cases: Cases<A, B, C>,
): (option: Option<A>) => B | C;
export function match<A, B, C>(cases: Cases<A, B, C>) {
  needCases("match", cases);
  return (option: Option<A>): B | C => {
    needSubject("match", "an option", option);
    return isSome(option)
      ? needCase("match", "onSome", cases.onSome).call(cases, option.value)
      : isNone(option)
        ? needCase("match", "onNone", cases.onNone).call(cases)
        : wrongSubject("match", "an option", option);
  };
}
