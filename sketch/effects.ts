import { performance } from "node:perf_hooks";
interface Op<Name extends string, Args, A> {
  readonly name: Name;
  readonly args: Args;
  readonly _A?: A;
}
/** A description of work: nothing runs until a runner starts the generator. */
interface Eff<A, Ops> {
  readonly [Symbol.iterator]: () => Generator<Ops, A, any>;
}
const gen = <A, Ops>(body: () => Generator<Ops, A, any>): Eff<A, Ops> => ({
  [Symbol.iterator]: body,
});
const op =
  <A, Args = void>() =>
  <const Name extends string>(name: Name) =>
  (args: Args): Eff<A, Op<Name, Args, A>> =>
    gen(function* () {
      return (yield { name, args }) as A;
    });
type Handler<O> =
  O extends Op<infer N, infer Args, infer A>
    ? { readonly [K in N]: (args: Args) => A }
    : never;
type Meet<U> = (U extends unknown ? (u: U) => void : never) extends (
  i: infer I,
) => void
  ? I
  : never;
type Named<Ops, N> = Extract<Ops, { readonly name: N }>;
/** A handler that answers and goes on (Koka calls it `fun`). It removes its operations from the type. */
const handle = <
  A,
  Ops extends Op<string, any, any>,
  H extends Partial<Meet<Handler<Ops>>>,
>(
  program: Eff<A, Ops>,
  h: H,
): Eff<A, Exclude<Ops, { readonly name: keyof H }>> =>
  gen(function* () {
    const it = program[Symbol.iterator]();
    let step = it.next();
    while (!step.done) {
      const o = step.value as any;
      step = it.next(o.name in h ? (h as any)[o.name](o.args) : yield o);
    }
    return step.value;
  });
/** A handler that never goes on (Koka calls it `final ctl`), such as a typed failure. */
const abort = <
  A,
  Ops extends Op<string, any, any>,
  const N extends Ops["name"],
  B,
>(
  program: Eff<A, Ops>,
  name: N,
  stop: (args: Named<Ops, N>["args"]) => B,
): Eff<A | B, Exclude<Ops, { readonly name: N }>> =>
  gen(function* () {
    const it = program[Symbol.iterator]();
    let step = it.next();
    while (!step.done) {
      const o = step.value as any;
      if (o.name === name) {
        it.return(undefined as any);
        return stop(o.args);
      }
      step = it.next(yield o);
    }
    return step.value;
  });
const run = <A>(program: Eff<A, never>): A =>
  program[Symbol.iterator]().next().value as A;

const price = op<number, string>()("price");
const log = op<void, string>()("log");
const fail = op<never, { code: string }>()("fail");
const total = (item: string, count: number) =>
  gen(function* () {
    if (count < 1) return yield* fail({ code: "BadCount" });
    const each = yield* price(item);
    yield* log(`${item} costs ${each}`);
    return each * count;
  });
const lines: string[] = [];
const priced = handle(total("tea", 3), {
  price: () => 4,
  log: line => {
    lines.push(line);
  },
});
const safe = abort(priced, "fail", ({ code }) => code);
const answer: number | string = run(safe);
console.log(
  answer,
  lines,
  run(
    abort(
      handle(total("tea", 0), { price: () => 4, log: () => {} }),
      "fail",
      f => f.code,
    ),
  ),
  "again",
  run(safe),
  lines.length,
);
// @ts-expect-error  a failure is still open, so it cannot run
run(priced);
// @ts-expect-error  the handler gives a text where the operation needs a number
handle(total("tea", 1), { price: () => "4" });
const deep = (n: number): Eff<number, never> =>
  gen(function* () {
    return n === 0 ? 0 : 1 + (yield* deep(n - 1));
  });
for (const n of [1000, 5000, 20000]) {
  try {
    console.log("depth", n, run(deep(n)));
  } catch (e) {
    console.log("depth", n, (e as Error).name);
  }
}
const loop = gen(function* () {
  let s = 0;
  for (let i = 0; i < 1e6; i++) s += yield* price("x");
  return s;
});
const t = performance.now();
run(handle(loop, { price: () => 1 }));
console.log("1e6 operations", Math.round(performance.now() - t), "ms");
