import * as O from "../src/option.ts";
import * as R from "../src/result.ts";
import { pipe } from "../src/pipe.ts";
const id = x => x,
  o = { onNone: id, onSome: id },
  r = { onFailure: id, onSuccess: id };
let bad = 0;
const steps = {
  "O.map": O.map(id),
  "O.flatMap": O.flatMap(id),
  "O.match": O.match(o),
  "R.map": R.map(id),
  "R.flatMap": R.flatMap(id),
  "R.match": R.match(r),
  "R.mapError": R.mapError(id),
  "R.fromOption": R.fromOption(id),
};
const wrong = {
  "O.map": [R.succeed(1)],
  "R.map": [O.some(1)],
  "R.fromOption": [R.succeed(1)],
};
for (const [name, step] of Object.entries(steps))
  for (const subject of [
    undefined,
    null,
    id,
    5,
    {},
    { _tag: "Other" },
    ...(wrong[name] ?? []),
  ])
    try {
      step(subject);
      bad++;
      console.log("no throw", name, subject);
    } catch (e) {
      if (
        !(e instanceof TypeError)
        || !e.message.startsWith(name.slice(2) + " needs")
      ) {
        bad++;
        console.log(name, subject, e.message);
      }
    }
for (let n = 0; n <= 10; n++)
  for (let at = 0; at <= n; at++)
    for (const w of [undefined, null, 5]) {
      let ran = 0;
      const list = Array.from({ length: n }, (_, i) =>
        i + 1 === at
          ? w
          : x => {
              ran++;
              return x * 2 + i;
            },
      );
      const ok = at === 0 && n <= 9;
      let out, err;
      try {
        out = pipe(1, ...list);
      } catch (e) {
        err = e;
      }
      const want = Array.from({ length: n }).reduce((x, _, i) => x * 2 + i, 1);
      if (
        ok
          ? out !== want || ran !== n
          : !(err instanceof TypeError) || !/^pipe/.test(err.message) || ran
      ) {
        bad++;
        console.log("pipe", n, at, w, out, err?.message, ran);
      }
    }
console.log("bad", bad);
const refused = (label, call, start) => {
  try {
    call();
    bad++;
    console.log("no throw", label);
  } catch (error) {
    if (!(error instanceof TypeError) || !error.message.startsWith(start)) {
      bad++;
      console.log(label, error.message);
    }
  }
};
for (const [name, M, here, there, field, other] of [
  ["O.match", O, O.some(1), O.none(), "onSome", "onNone"],
  ["R.match", R, R.succeed(1), R.fail(1), "onSuccess", "onFailure"],
]) {
  refused(name + " no cases", () => M.match(undefined), "match needs");
  // The other case must not be read.
  const cases = {
    [field]: 5,
    get [other]() {
      throw Error("read the other case");
    },
  };
  refused(
    name + " wrong case",
    () => M.match(cases)(here),
    "match needs a function as " + field,
  );
  refused(
    name + " old style",
    () => M.match(here, cases)(there),
    "match needs a function as " + other,
  );
}
console.log("bad", bad);
process.exitCode = bad ? 1 : 0;
