import assert from "node:assert/strict";
import { cpus } from "node:os";
import { effect, effected } from "tinyeffect";

import { sketch } from "./sketch.mjs";
const price = effect("price");
const tiny = {
  gen: effected,
  price,
  run: p => p.runSync(),
  handle: (p, h) => p.resume("price", h.price),
};
console.log(process.version, process.platform, process.arch, cpus()[0].model);
for (const [name, lib] of Object.entries({ tiny, sketch })) {
  const deep = n =>
    lib.gen(function* () {
      return n === 0 ? 0 : 1 + (yield* deep(n - 1));
    });
  for (const depth of [
    100, 500, 1000, 1500, 2000, 2500, 3000, 4000, 5000, 20000,
  ]) {
    try {
      assert.equal(lib.run(deep(depth)), depth);
      console.log(name, depth, "ok");
    } catch (e) {
      if (!(e instanceof RangeError && /call stack/.test(e.message))) throw e;
      console.log(name, depth, "overflow");
    }
  }
}
const count = 1_000_000;
function workload({ gen, price, handle, run }) {
  const p = gen(function* () {
    let sum = 0;
    for (let i = 0; i < count; i++) sum += yield* price("x");
    return sum;
  });
  const handled = handle(p, { price: () => 1 });
  return () => run(handled);
}
const tasks = { tiny: workload(tiny), sketch: workload(sketch) };
const times = { tiny: [], sketch: [] };
for (let round = 0; round <= 7; round++) {
  const order = Object.keys(tasks);
  if (round % 2) order.reverse();
  for (const name of order) {
    const start = performance.now();
    const sum = tasks[name]();
    const ms = performance.now() - start;
    assert.equal(sum, count);
    if (round) times[name].push(Math.round(ms));
  }
}
for (const [name, samples] of Object.entries(times))
  console.log(name, samples, "median ms", samples.toSorted((a, b) => a - b)[3]);
