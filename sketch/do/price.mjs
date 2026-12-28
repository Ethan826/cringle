import assert from "node:assert/strict";
import * as O from "./option.ts";
import * as R from "./result.ts";
import { pipe } from "./pipe.ts";
import * as P from "./program.ts";
import { handle, operation } from "./handler.ts";
import {
  classified,
  cost,
  fixed,
  http,
  online,
  price,
  total,
} from "./price.ts";

const done = value => ["Done", value];
const failure = error => ["Failure", error];
const observe = outcome => {
  if (outcome._tag === "Done") return done(outcome.value);
  if (outcome._tag === "Failure") return failure(outcome.error);
  assert.equal(outcome._tag, "None");
  return ["None"];
};

// Runs a program whose only open request is HTTP and records each request.
const trace = (program, response) => {
  const asked = [];
  const answerHttp = handle(http, item => {
    asked.push(item);
    return P.succeed(response);
  });
  const answered = pipe(program, answerHttp);
  return { asked, outcome: observe(P.run(answered)) };
};

// Expected values are worked out by hand from the theorems in Order.lean:
// missing_first, failed_count, constant_total, online_total and
// classified_signals.
const tea = O.some("tea");
const three = R.succeed(3);
const badCount = R.fail("BadCount");
const unavailable = R.fail("Unavailable");
for (const [name, handler, item, count, response, asked, outcome] of [
  ["fixed", fixed(4), tea, three, unavailable, [], done(12)],
  ["online", online, tea, three, R.succeed(4), ["tea"], done(12)],
  ["online", online, tea, three, badCount, ["tea"], failure("BadCount")],
  ["online", online, tea, three, unavailable, ["tea"], failure("Unavailable")],
  ["classified", classified, tea, three, R.succeed(4), ["tea"], done(12)],
  [
    "classified",
    classified,
    tea,
    three,
    badCount,
    ["tea"],
    failure("Unavailable"),
  ],
  [
    "classified",
    classified,
    tea,
    three,
    unavailable,
    ["tea"],
    failure("Unavailable"),
  ],
  ...[
    ["fixed", fixed(4)],
    ["online", online],
    ["classified", classified],
  ].flatMap(([label, h]) => [
    [label, h, O.none(), badCount, R.succeed(4), [], ["None"]],
    [label, h, tea, badCount, R.succeed(4), [], failure("BadCount")],
  ]),
])
  assert.deepEqual(
    trace(handler(total(item, count)), response),
    { asked, outcome },
    name,
  );

// Equal display names, different identities.
const makeOperation = operation();
const resale = makeOperation(Symbol("Price"), "price");
const seen = [];
const answer = (label, value) => item => {
  seen.push(`${label} ${item}`);
  return P.succeed(value);
};
const both = P.gen(function* () {
  return [yield* price("tea"), yield* resale("cup")];
});
const outer = handle(resale, answer("resale", 2));
const inner = handle(price, answer("price", 1));
assert.deepEqual(observe(pipe(both, inner, outer, P.run)), done([1, 2]));
assert.deepEqual(seen.splice(0), ["price tea", "resale cup"]);
assert.deepEqual(observe(pipe(both, outer, inner, P.run)), done([1, 2]));

// Handler laws from Handlers.lean, on examples.
const unused = handle(resale, () => assert.fail("resale was never asked"));
assert.deepEqual(
  trace(pipe(cost({ item: "tea", count: 3 }), online, unused), R.succeed(4)),
  {
    asked: ["tea"],
    outcome: done(12),
  },
);
const twice = n => cost({ item: "tea", count: n });
const whole = P.gen(function* () {
  return yield* twice(yield* price("tea"));
});
const parts = P.gen(function* () {
  return yield* online(twice(yield* online(price("tea"))));
});
for (const response of [R.succeed(3), unavailable])
  assert.deepEqual(trace(online(whole), response), trace(parts, response));

// Cleanup. Each block notes when it closes. Two unrelated handlers sit
// between the block and the code that stops it.
const events = [];
const log = makeOperation(Symbol("Log"), "log");
const noting = handle(log, line => {
  events.push(line);
  return P.succeed(undefined);
});
const scope = (name, body) =>
  P.gen(function* () {
    try {
      return yield* body;
    } finally {
      events.push(`close ${name}`);
    }
  });
const idle = makeOperation(Symbol("Idle"), "idle");
const unrelated = handle(idle, () => assert.fail("idle was never asked"));
const nested = body => scope("outer", unrelated(inner(scope("inner", body))));
const closed = ["close inner", "close outer"];
const expectCleanup = (program, outcome, expected = closed) => {
  for (const run of ["first", "second"]) {
    assert.deepEqual(observe(P.run(program)), outcome, run);
    assert.deepEqual(events.splice(0), expected, run);
  }
};
expectCleanup(nested(P.succeed(1)), done(1));
expectCleanup(nested(O.none()), ["None"]);
expectCleanup(nested(badCount), failure("BadCount"));

// The clause stops the program, after closing itself.
const refusing = handle(resale, () => scope("clause", unavailable));
expectCleanup(refusing(nested(resale("cup"))), failure("Unavailable"), [
  "close clause",
  ...closed,
]);

// The clause throws. The block closes and the exception escapes.
const throwing = handle(resale, () => {
  throw Error("clause");
});
assert.throws(() => P.run(throwing(nested(resale("cup")))), /clause/);
assert.deepEqual(events.splice(0), closed);

// A plain finally can make a request on a normal exit. After a stop the
// request is refused, since answering it could resume the caller.
const asking = body =>
  P.gen(function* () {
    try {
      return yield* body;
    } finally {
      yield* log("asked");
      events.push("after");
    }
  });
expectCleanup(pipe(asking(P.succeed(1)), unrelated, noting), done(1), [
  "asked",
  "after",
]);
assert.throws(
  () => P.run(pipe(asking(O.none()), unrelated, noting)),
  /during cleanup/,
);
assert.deepEqual(events, []);

// A stop during cleanup is reported, after the enclosing blocks close.
const stopping = P.gen(function* () {
  try {
    yield* O.none();
  } finally {
    yield* badCount;
  }
});
assert.throws(() => P.run(nested(stopping)), /during cleanup/);
assert.deepEqual(events.splice(0), closed);
console.log("Price handlers, identity, handler laws and nested cleanup passed");
