// Optional probe. Resolve Effect from a caller-supplied project, never a
// dependency of the sketch. Run from this folder with node compare.mjs PATH.
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { Option, Result } from "./core.ts";
const load = createRequire(resolve(process.argv[2], "package.json"));
function probe(name, O, R) {
  for (const [M, stop] of [
    [O, O.none()],
    [R, R.fail("bad")],
  ]) {
    let closed = false;
    const outcome = M.gen(function* () {
      try {
        yield* stop;
      } finally {
        closed = true;
      }
    });
    console.log(name, outcome._tag, { closed });
  }
}
probe("Cringle", Option, Result);
probe(
  "Effect " + load("effect/package.json").version,
  load("effect/Option"),
  load("effect/Result"),
);
