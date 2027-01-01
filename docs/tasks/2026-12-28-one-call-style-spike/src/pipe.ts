type Step = (value: unknown) => unknown;

/** Throws unless each argument after the first is a step that `pipe` can run. */
const needSteps = (given: IArguments): void => {
  if (given.length > 10)
    throw new TypeError(
      `pipe takes at most 9 steps and got ${given.length - 1}.`,
    );
  for (let index = 1; index < given.length; index += 1)
    if (typeof given[index] !== "function")
      throw new TypeError(`pipe needs a function as step ${index}.`);
};

export function pipe<A>(a: A): A;
export function pipe<A, B>(a: A, ab: (a: A) => B): B;
export function pipe<A, B, C>(a: A, ab: (a: A) => B, bc: (b: B) => C): C;
export function pipe<A, B, C, D>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
): D;
export function pipe<A, B, C, D, E>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
): E;
export function pipe<A, B, C, D, E, F>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F,
): F;
export function pipe<A, B, C, D, E, F, G>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F,
  fg: (f: F) => G,
): G;
export function pipe<A, B, C, D, E, F, G, H>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F,
  fg: (f: F) => G,
  gh: (g: G) => H,
): H;
export function pipe<A, B, C, D, E, F, G, H, I>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F,
  fg: (f: F) => G,
  gh: (g: G) => H,
  hi: (h: H) => I,
): I;
export function pipe<A, B, C, D, E, F, G, H, I, J>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F,
  fg: (f: F) => G,
  gh: (g: G) => H,
  hi: (h: H) => I,
  ij: (i: I) => J,
): J;
export function pipe(
  a: unknown,
  ab?: Step,
  bc?: Step,
  cd?: Step,
  de?: Step,
  ef?: Step,
  fg?: Step,
  gh?: Step,
  hi?: Step,
  ij?: Step,
): unknown {
  needSteps(arguments);
  if (ab === undefined) return a;
  const b = ab(a);
  if (bc === undefined) return b;
  const c = bc(b);
  if (cd === undefined) return c;
  const d = cd(c);
  if (de === undefined) return d;
  const e = de(d);
  if (ef === undefined) return e;
  const f = ef(e);
  if (fg === undefined) return f;
  const g = fg(f);
  if (gh === undefined) return g;
  const h = gh(g);
  if (hi === undefined) return h;
  const i = hi(h);
  if (ij === undefined) return i;
  const j = ij(i);
  return j;
}
