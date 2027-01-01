/** A step of `pipe` as the body sees it, after the check of the steps. */
type Step = (value: unknown) => unknown;

/** The most steps that `pipe` takes. */
const mostSteps = 9;

/** 1 for a function, which may be a step, and 0 for anything else. */
const isStep = (step: unknown): number => (typeof step === "function" ? 1 : 0);

/**
 * Throws the error that says what is wrong with the steps of `pipe`. Only a
 * wrong call builds the array of its steps.
 */
const refuse = (steps: ReadonlyArray<unknown>): never => {
  const wrong = steps.findIndex(step => isStep(step) === 0) + 1;
  throw new TypeError(
    steps.length > mostSteps
      ? `pipe takes at most ${mostSteps} steps, and got ${steps.length}.`
      : `pipe needs a function as step ${wrong}.`,
  );
};

/**
 * Gives `a` back, as the same object. With steps, `pipe(a, ab, bc)` gives
 * `bc(ab(a))`: each step runs once, in order, with one argument, the value
 * of the step before. An error that a step throws passes through as it is,
 * and later steps do not run. Before any step runs, `pipe` throws a
 * `TypeError` if a step is not a function, or if it gets more than nine.
 */
export function pipe<A>(a: A): A;
/** `pipe` with one step. It gives `ab(a)`. */
export function pipe<A, B>(a: A, ab: (a: A) => B): B;
/** `pipe` with two steps. Each step takes the value of the one before. */
export function pipe<A, B, C>(a: A, ab: (a: A) => B, bc: (b: B) => C): C;
/** `pipe` with three steps. Each step takes the value of the one before. */
export function pipe<A, B, C, D>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
): D;
/** `pipe` with four steps. Each step takes the value of the one before. */
export function pipe<A, B, C, D, E>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
): E;
/** `pipe` with five steps. Each step takes the value of the one before. */
export function pipe<A, B, C, D, E, F>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F,
): F;
/** `pipe` with six steps. Each step takes the value of the one before. */
export function pipe<A, B, C, D, E, F, G>(
  a: A,
  ab: (a: A) => B,
  bc: (b: B) => C,
  cd: (c: C) => D,
  de: (d: D) => E,
  ef: (e: E) => F,
  fg: (f: F) => G,
): G;
/** `pipe` with seven steps. Each step takes the value of the one before. */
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
/** `pipe` with eight steps. Each step takes the value of the one before. */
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
/** `pipe` with nine steps, the most it takes. */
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
  const steps =
    isStep(ab)
    + isStep(bc)
    + isStep(cd)
    + isStep(de)
    + isStep(ef)
    + isStep(fg)
    + isStep(gh)
    + isStep(hi)
    + isStep(ij);
  if (arguments.length > 1 && steps !== arguments.length - 1)
    return refuse(Array.from(arguments).slice(1));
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
  return ij(i);
}
