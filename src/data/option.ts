import {
  needCase,
  needCases,
  needSubject,
  wrongSubject,
} from "../generic/arguments.ts";
import {
  type AnyOption,
  isNone,
  isSome,
  type Option,
  type ValueOf,
} from "./option-core.ts";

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

/**
 * The two cases that `match` chooses between. `onNone` takes nothing, and
 * `onSome` takes the present value. Their results may differ in type.
 */
type Cases<A, B, C> = {
  readonly onNone: () => B;
  readonly onSome: (value: A) => C;
};

/**
 * Takes the cases and returns a step that matches an option. In a pipe,
 * TypeScript reads the input of `onSome` from the option, which may be a
 * union of options. The step calls `onSome` with the value of a present
 * option, or `onNone` for an absent one, and returns its result unchanged.
 * It reads only the case that applies, and calls it as a method of the
 * cases, so the cases are its `this`. An error that a case throws passes
 * through as it is. Making the step reads no case, and throws a `TypeError`
 * if the cases are `undefined` or `null`. The step throws a `TypeError` for
 * a subject that is not an option, and for a case that applies and is not a
 * function.
 */
export function match<O extends AnyOption, B, C = B>(
  cases: Cases<ValueOf<O>, B, C>,
): (option: O) => B | C;
/**
 * Takes cases whose inputs have written types, and returns a step that
 * matches an option of that type. It behaves as the signature above.
 */
export function match<A, B, C = B>(
  cases: Cases<A, B, C>,
): (option: Option<A>) => B | C;
export function match<A, B, C>(cases: Cases<A, B, C>) {
  needCases("match", cases);
  return (option: Option<A>): B | C => {
    needSubject("match", "an option", option);
    if (isSome(option)) {
      needCase("match", "onSome", cases.onSome);
      return cases.onSome(option.value);
    }
    if (isNone(option)) {
      needCase("match", "onNone", cases.onNone);
      return cases.onNone();
    }
    return wrongSubject("match", "an option", option);
  };
}
