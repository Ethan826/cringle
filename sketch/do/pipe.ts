type Step<A, B> = (value: A) => B;

interface Pipe {
  <A, B>(value: A, first: Step<A, B>): B;
  <A, B, C>(value: A, first: Step<A, B>, second: Step<B, C>): C;
  <A, B, C, D>(
    value: A,
    first: Step<A, B>,
    second: Step<B, C>,
    third: Step<C, D>,
  ): D;
}

/** Apply one to three steps from left to right, preserving each result type. */
export const pipe: Pipe = <A, B, C = B, D = C>(
  value: A,
  first: Step<A, B>,
  second?: Step<B, C>,
  third?: Step<C, D>,
) => {
  const afterFirst = first(value);
  if (!second) return afterFirst;
  const afterSecond = second(afterFirst);
  return third ? third(afterSecond) : afterSecond;
};
