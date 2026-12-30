// Rule 10 of docs/design.md: a handler answers only its own operation. See F16,
// F33 and F58 in docs/findings.md.
import assert from "node:assert/strict";
import { test } from "node:test";
import { promise, scoped, sync, addFinalizer } from "./effects.ts";
import { cancelled, done, isDefect } from "./exit.ts";
import { CleanupError, ensuring } from "./exits.ts";
import { handle, operation } from "./handler.ts";
import { gen, succeed } from "./program.ts";
import * as Recover from "./recover.ts";
import { runPromiseExit, runSyncExit } from "./run.ts";

const key = "shop/Price";
const make = () => operation()(key);
const answering = (asked, answer) => handle(asked, () => succeed(answer));
const never = asked => handle(asked, () => assert.fail("the wrong clause ran"));
const unanswered = /No handler for a request: shop\/Price/;
const refused = exit => {
  assert.ok(isDefect(exit));
  assert.match(exit.error.message, unanswered);
};
/** Settles whatever the program throws. */
const settled = program =>
  gen(function* () {
    try {
      return yield* program;
    } catch {
      return "settled";
    }
  });

test("rule 10: a request passes a handler of another operation with its key", () => {
  const [price, shipping] = [make(), make()];
  const both = gen(function* () {
    return [yield* price("tea"), yield* shipping("tea")];
  });
  const [cost, freight] = [answering(price, 7), answering(shipping, 11)];
  assert.deepEqual(runSyncExit(cost(freight(both))), done([7, 11]));
  assert.deepEqual(runSyncExit(freight(cost(both))), done([7, 11]));
  const passed = answering(shipping, 11)(never(price)(shipping("tea")));
  assert.deepEqual(runSyncExit(passed), done(11));
});

test("rule 10: the nearest handler of the operation answers", () => {
  const price = make();
  const program = never(price)(answering(price, 7)(price("tea")));
  assert.deepEqual(runSyncExit(program), done(7));
});

test("rule 10: without its handler the program ends, and cleanup runs", async () => {
  const [price, shipping] = [make(), make()];
  const events = [];
  const body = gen(function* () {
    yield* settled(shipping("tea"));
    events.push("went on");
  });
  const cleanup = gen(function* () {
    events.push("cleanup");
  });
  const program = ensuring(cleanup)(never(price)(body));
  refused(runSyncExit(program));
  refused(await runPromiseExit(program));
  assert.deepEqual(events, ["cleanup", "cleanup"]);
  const recovered = Recover.catch(() => assert.fail("it recovered"));
  refused(runSyncExit(recovered(program)));
});

test("rule 10: a clause that asks another operation is not answered by its own", () => {
  const [price, shipping] = [make(), make()];
  const program = handle(price, () => shipping("tea"))(price("tea"));
  refused(runSyncExit(program));
});

test("rules 5 and 10: in cleanup it is a cleanup error", () => {
  const [price, shipping] = [make(), make()];
  const after = cleanup => never(price)(ensuring(cleanup)(succeed(1)));
  const { error } = runSyncExit(after(shipping("tea")));
  assert.ok(error instanceof CleanupError);
  assert.match(error.errors[0].message, unanswered);
  assert.deepEqual(runSyncExit(after(settled(shipping("tea")))), done(1));
});

test("rules 8 and 10: a cancellation seen before the request wins", async () => {
  const controller = new AbortController();
  const program = gen(function* () {
    yield* sync(() => controller.abort("stop"));
    yield* make()("tea");
  });
  const exit = await runPromiseExit(program, controller.signal);
  assert.deepEqual(exit, cancelled("stop"));
  const own = new AbortController();
  const itself = gen(function* () {
    own.abort("stop");
    yield* make()("tea");
  });
  assert.deepEqual(await runPromiseExit(itself, own.signal), cancelled("stop"));
});

test("F33: a function that makes an operation twice gives two operations", () => {
  const [one, two] = [make(), make()];
  refused(runSyncExit(answering(one, 1)(two("tea"))));
  const program = answering(two, 2)(never(one)(two("tea")));
  assert.deepEqual(runSyncExit(program), done(2));
});

test("rule 10: no key reaches what the library supplies", async () => {
  const taken = ["cringle/IO", "cringle/Async", "cringle/Scope"].map(name =>
    never(operation()(name)),
  );
  const shut = program => taken.reduce((inner, wrap) => wrap(inner), program);
  let closed = 0;
  const program = gen(function* () {
    yield* addFinalizer(sync(() => (closed += 1)));
    return (yield* sync(() => 1)) + (yield* promise(async () => 2));
  });
  assert.deepEqual(await runPromiseExit(scoped(shut(program))), done(3));
  assert.equal(closed, 1);
  const mine = operation()("cringle/IO");
  const asked = mine(() => assert.fail("the runner did the work"));
  const { error } = runSyncExit(asked);
  assert.match(error.message, /No handler for a request: cringle\/IO/);
});

test("rule 10: the error says where the operation was declared", () => {
  const declareHere = () => operation()(key);
  const { error } = runSyncExit(declareHere()("tea"));
  assert.match(error.message, unanswered);
  assert.match(error.cause.message, /shop\/Price was declared here/);
  assert.match(error.cause.stack, /operations\.mjs:\d+/);
});
