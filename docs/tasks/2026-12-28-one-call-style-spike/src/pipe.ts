type Step = (value: unknown) => unknown;

const mostSteps = 9;
const isStep = (step: unknown): number => (typeof step === "function" ? 1 : 0);

/** Says what is wrong with the arguments of `pipe`. It builds an array, so only a wrong call pays. */
const refuse = (steps: ReadonlyArray<unknown>): never => {
  const wrong = steps.findIndex(step => isStep(step) === 0) + 1;
  throw new TypeError(
    steps.length > mostSteps
      ? `pipe takes at most ${mostSteps} steps and got ${steps.length}.`
      : `pipe needs a function as step ${wrong}.`,
  );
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
  const j = ij(i);
  return j;
}
