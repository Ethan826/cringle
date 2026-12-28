import assert from "node:assert/strict";
import { effect, effected, Effected, effectify, error } from "tinyeffect";

const ask = effect("ask");
const fail = error("bad");
const boom = new Error("boom");
const watchdog = setTimeout(() => {
  throw Error("runner stalled");
}, 3000);
function check(name, actual, expected) {
  console.log(name, JSON.stringify(actual));
  assert.deepEqual(actual, expected);
}

const events = [];
const scope = body =>
  effected(function* () {
    events.push("open");
    try {
      return yield* body();
    } finally {
      events.push("close");
    }
  });
const reusable = scope(function* () {
  return yield* ask();
}).resume("ask", () => 42);
check("lazy", events, []);
check(
  "repeat",
  [reusable.runSync(), reusable.runSync(), events.splice(0)],
  [42, 42, ["open", "close", "open", "close"]],
);
assert.throws(
  () =>
    scope(function* () {
      throw boom;
    }).runSync(),
  boom,
);
check("body throws", events.splice(0), ["open", "close"]);
const request = scope(function* () {
  return yield* ask();
});
assert.throws(
  () =>
    request
      .resume("ask", () => {
        throw boom;
      })
      .runSync(),
  boom,
);
check("handler throws", events.splice(0), ["open"]);
check(
  "terminate",
  [request.terminate("ask", () => "stop").runSync(), events.splice(0)],
  ["stop", ["open"]],
);
const bad = scope(function* () {
  return yield* fail();
});
check(
  "outer catch",
  [bad.catch("bad", () => "caught").runSync(), events.splice(0)],
  ["caught", ["open"]],
);
const inner = scope(function* () {
  return yield* bad.catch("bad", () => "caught");
});
check(
  "inner catch",
  [inner.runSync(), events.splice(0)],
  ["caught", ["open", "open", "close"]],
);
await assert.rejects(
  scope(function* () {
    yield* effectify(Promise.reject(boom));
  }).runAsync(),
  boom,
);
check("promise rejects", events.splice(0), ["open"]);
check(
  "double resume",
  [
    request
      .handle("ask", ({ resume }) => {
        resume(1);
        resume(2);
      })
      .runSync(),
    events.splice(0),
  ],
  [1, ["open", "close"]],
);

for (const mode of ["success", "reject", "typed"]) {
  const gate = Promise.withResolvers();
  const sibling = scope(function* () {
    yield* effectify(gate.promise.then(() => events.push("host finished")));
    events.push("continued");
    return 1;
  });
  const other = effected(function* () {
    yield* effectify(Promise.resolve());
    if (mode === "typed") return yield* fail();
    if (mode === "reject") yield* effectify(Promise.reject(boom));
    return 2;
  });
  const parent = Effected.all([sibling, other])
    .catch("bad", () => "caught")
    .runAsync();
  if (mode === "success") {
    gate.resolve();
    check(mode, await parent, [1, 2]);
  } else {
    if (mode === "typed") assert.equal(await parent, "caught");
    else await assert.rejects(parent, boom);
    events.push("parent settled");
    gate.resolve();
  }
  await new Promise(resolve => setImmediate(resolve));
  check(
    "parallel " + mode,
    events.splice(0),
    mode === "success"
      ? ["open", "host finished", "continued", "close"]
      : mode === "reject"
        ? ["open", "parent settled", "host finished", "continued", "close"]
        : ["open", "parent settled", "host finished"],
  );
}

const controller = new AbortController();
const suspended = scope(function* () {
  yield* effectify(
    new Promise((_, reject) => {
      controller.signal.addEventListener(
        "abort",
        () => reject(controller.signal.reason),
        { once: true },
      );
    }),
  );
}).runAsync();
controller.abort(boom);
await assert.rejects(suspended, boom);
check("caller cancels host operation", events.splice(0), ["open"]);

const defer = effect("defer");
for (const stop of [false, true]) {
  const actions = [];
  const program = effected(function* () {
    yield* defer(() => events.push("first"));
    yield* defer(() => events.push("second"));
    if (stop) yield* fail();
  })
    .resume("defer", fn => {
      actions.push(fn);
    })
    .tap(() => actions.forEach(fn => fn()));
  program.catch("bad", () => "caught").runSync();
  check(
    "README defer, stop=" + stop,
    events.splice(0),
    stop ? [] : ["first", "second"],
  );
}

const { sketch } = await import("./sketch.mjs");
for (const wrap of [false, true]) {
  const body = sketch.gen(function* () {
    events.push("open");
    try {
      yield* sketch.fail({ code: "bad" });
    } finally {
      events.push("close");
    }
  });
  const p = wrap ? sketch.handle(body, { price: () => 1 }) : body;
  assert.equal(sketch.run(sketch.abort(p, "fail", e => e.code)), "bad");
  check(
    "sketch, intervening handler=" + wrap,
    events.splice(0),
    wrap ? ["open"] : ["open", "close"],
  );
}
clearTimeout(watchdog);
