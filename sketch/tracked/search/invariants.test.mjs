// The checker has to reject broken runs. Each case takes the events of a real
// run and breaks one thing.
import assert from "node:assert/strict";
import { test } from "node:test";
import { actual } from "./actual.mjs";
import { problemsIn } from "./invariants.mjs";
import { closed, numbered } from "./programs.mjs";

const leaf = type => ({ type });
const acquire = { type: "acquire", how: "works" };
const seq = (first, second) => ({ type: "seq", first, second });
const run = (body, abortAt = 0, mode = "sync") =>
  actual(numbered(closed(body)), abortAt, mode);
const at = (events, kind, nth = 0) =>
  events.indexOf(events.filter(event => event.kind === kind)[nth]);
const without = (events, index) => events.toSpliced(index, 1);
const move = (events, from, to) =>
  without(events, from).toSpliced(to, 0, events[from]);

test("Ownership over every prefix of a run", async () => {
  const real = await run(seq(acquire, acquire));
  const { events } = real;
  assert.deepEqual(problemsIn(real), []);
  const second = at(events, "release", 1);
  const broken = {
    "a release is missing": without(events, second),
    "a release ran twice": events.toSpliced(second, 0, events[second]),
    "the oldest closed first": move(events, second, at(events, "release")),
    "a release came before its open": move(events, second, at(events, "open")),
    "the scope left first": move(events, at(events, "leave"), second),
    "the body went on during release": events.toSpliced(second, 0, {
      ...events[at(events, "then")],
    }),
  };
  for (const [name, changed] of Object.entries(broken))
    assert.notDeepEqual(problemsIn({ ...real, events: changed }), [], name);
});

test("An abort, with one handler for the body and its cleanup", async () => {
  const asks = seq(leaf("ask"), leaf("ask"));
  const program = { type: "ensuring", body: asks, cleanup: leaf("ask") };
  const real = await run(program, 1);
  const { events } = real;
  assert.deepEqual(problemsIn(real), []);
  const again = [...events.slice(0, -1), events[at(events, "io")]];
  const extra = { ...real, events: [...again, events.at(-1)] };
  assert.deepEqual(problemsIn(extra), ["io3 ran after the abort"]);
  const hidden = { ...real, primary: "Done" };
  assert.deepEqual(problemsIn(hidden), ["Done hides the abort"]);
});

test("A stop, with code after it", async () => {
  const real = await run(seq(leaf("stop"), leaf("io")));
  assert.deepEqual(problemsIn(real), []);
  const { events } = real;
  const next = { kind: "io", id: 9, region: "body" };
  const resumed = events.toSpliced(at(events, "stop") + 1, 0, next);
  assert.deepEqual(problemsIn({ ...real, events: resumed }), [
    "io9 ran after stop5",
  ]);
});

test("A clause of the wrong handler, and a body that nobody answers", async () => {
  const ask = of => ({ type: "ask", of });
  const handle = (of, body) => ({
    type: "handle",
    of,
    clause: leaf("io"),
    body,
  });
  const real = await run(handle(1, handle(0, ask(1))));
  assert.deepEqual(problemsIn(real), []);
  const clause = at(real.events, "clause");
  const [outer, inner] = real.events[clause].blocks
    .map(block => /^handle (\d+)/.exec(block)?.[1])
    .filter(Boolean)
    .slice(-2)
    .map(Number);
  assert.equal(real.events[clause].id, outer);
  const wrong = real.events.with(clause, { ...real.events[clause], id: inner });
  assert.deepEqual(problemsIn({ ...real, events: wrong }), [
    `handler ${inner} answered a request that is not its own`,
  ]);
  const lost = await run(ask(1));
  assert.deepEqual(problemsIn(lost), []);
  assert.equal(lost.primary, "Defect unanswered");
  const caught = { kind: "catch", id: 9, region: "body", blocks: [] };
  const resumed = lost.events.toSpliced(-1, 0, caught);
  assert.match(
    problemsIn({ ...lost, events: resumed })[0],
    /^catch9 ran after/,
  );
});

test("A closing finally that gets an answer", async () => {
  const real = await run({ type: "asking", body: leaf("stop") });
  assert.deepEqual(problemsIn(real), []);
  const asked = at(real.events, "request");
  const { of, blocks } = real.events[asked];
  const [, id] = /^handle (\d+)/.exec(blocks.at(-1));
  const place = { of, blocks, region: "body" };
  const answer = { kind: "clause", id: Number(id), ...place };
  const answered = real.events.toSpliced(asked + 1, 0, answer);
  const [problem] = problemsIn({ ...real, events: answered });
  assert.match(problem ?? "", /^clause\d+ ran after stop/);
});

test("Two steps at once", async () => {
  const real = await run(seq(leaf("io"), leaf("io")), 0, "promise");
  assert.deepEqual(problemsIn(real), []);
  const { events } = real;
  const overlapping = move(events, at(events, "end"), at(events, "end", 1));
  assert.notDeepEqual(problemsIn({ ...real, events: overlapping }), []);
});

test("A throw in a closing finally excuses only what it can restart", async () => {
  const failing = { type: "last", body: leaf("io"), last: leaf("raise") };
  const caught = body => ({ type: "catch", body, next: leaf("ret") });
  // JavaScript lets this catch go on, since no block of the library is between.
  const legal = await run(caught(failing), 1);
  assert.ok(at(legal.events, "catch") > at(legal.events, "raise"));
  assert.deepEqual(problemsIn(legal), []);
  // A block of the library keeps its caller closed. Each event here is what a
  // library without that would record.
  const { events } = legal;
  const wake = events[at(events, "catch")];
  for (const body of [
    { type: "ensuring", body: failing, cleanup: leaf("ret") },
    { type: "scoped", body: failing },
    { type: "recover", body: failing, next: leaf("ret") },
    { type: "recover", body: leaf("stop"), next: failing },
    { type: "handle", clause: failing, body: leaf("ask") },
  ]) {
    const real = await run(caught(body), 1);
    assert.deepEqual(problemsIn(real), [], body.type);
    const after = at(real.events, "raise") + 1;
    const woken = real.events.toSpliced(after, 0, wake);
    const problems = problemsIn({ ...real, events: woken });
    assert.match(problems[0] ?? "", /^catch/, body.type);
  }
});

test("The error of a body comes before those of its cleanup", async () => {
  const cleanup = {
    type: "ensuring",
    body: leaf("raise"),
    cleanup: leaf("raise"),
  };
  const real = await run({ type: "ensuring", body: leaf("stop"), cleanup });
  const [body, close] = real.events
    .filter(({ kind }) => kind === "raise")
    .map(({ id }) => `e${id}`);
  assert.deepEqual(problemsIn({ ...real, errors: [body, close] }), []);
  assert.deepEqual(problemsIn({ ...real, errors: [close, body] }), [
    `${close} is listed before ${body}`,
  ]);
});
