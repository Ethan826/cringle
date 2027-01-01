// Rule 10 of docs/design.md: a handler answers only its own operation. See F16,
// F33 and F58 in docs/findings.md.
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { test } from "node:test";
import { fail } from "../do/result.ts";
import {
  acquireRelease,
  addFinalizer,
  promise,
  scoped,
  sync,
} from "./effects.ts";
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

test("rules 5 and 10: so it is in a release and in a finalizer", () => {
  const release = cleanup =>
    acquireRelease(
      sync(() => 0),
      () => cleanup,
    );
  for (const owes of [release, addFinalizer]) {
    const after = cleanup =>
      scoped(
        gen(function* () {
          yield* owes(cleanup);
          return 1;
        }),
      );
    const { error } = runSyncExit(after(make()("tea")));
    assert.ok(error instanceof CleanupError);
    assert.match(error.errors[0].message, unanswered);
    assert.deepEqual(runSyncExit(after(settled(make()("tea")))), done(1));
  }
});

test("rules 2 and 10: in a plain finally no catch sees the error", () => {
  const caught = [];
  const last = gen(function* () {
    try {
      yield* make()("tea");
    } catch (error) {
      caught.push(error);
    }
  });
  const around = body =>
    gen(function* () {
      try {
        return yield* body;
      } finally {
        yield* last;
      }
    });
  const thrown = gen(function* () {
    throw Error("first");
  });
  refused(runSyncExit(around(succeed(1))));
  refused(runSyncExit(around(thrown)));
  // After a stop the program closes, and rule 2 refuses the request.
  const stopped = runSyncExit(around(fail({ _tag: "Stop" })));
  assert.equal(stopped._tag, "CleanupFailed");
  assert.deepEqual(caught, []);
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
  const taken = ["cringle/IO", "cringle/Async", "cringle/Scope"];
  const handlers = taken.map(name => never(operation()(name)));
  const shut = program =>
    handlers.reduce((inner, wrap) => wrap(inner), program);
  let closed = 0;
  const program = gen(function* () {
    yield* addFinalizer(sync(() => (closed += 1)));
    return (yield* sync(() => 1)) + (yield* promise(async () => 2));
  });
  assert.deepEqual(await runPromiseExit(scoped(shut(program))), done(3));
  assert.equal(closed, 1);
  for (const name of taken) {
    const asked = operation()(name)(() => assert.fail("the runner did it"));
    for (const exit of [runSyncExit(asked), await runPromiseExit(asked)]) {
      assert.ok(isDefect(exit));
      assert.equal(exit.error.message, `No handler for a request: ${name}`);
    }
  }
});

test("rule 10: the error says where the operation was declared", () => {
  const declareHere = () => operation()(key);
  const { error } = runSyncExit(declareHere()("tea"));
  assert.match(error.message, unanswered);
  assert.match(error.cause.message, /shop\/Price was declared here/);
  assert.match(error.cause.stack, /operations\.mjs:\d+/);
});

test("rule 10: a wrapper with all that an operation has is that operation", () => {
  const price = make();
  const wrapper = Object.assign(input => price(input), price);
  assert.deepEqual(runSyncExit(answering(wrapper, 7)(wrapper("tea"))), done(7));
  assert.deepEqual(runSyncExit(answering(price, 7)(wrapper("tea"))), done(7));
});

test("rule 7: the error of a missing scope says so", () => {
  const { error } = runSyncExit(addFinalizer(succeed(0)));
  assert.match(error.message, /No scope/);
});

test("F58: two loaded copies of the library", async () => {
  const folder = mkdtempSync(join(tmpdir(), "cringle-copy-"));
  try {
    cpSync(fileURLToPath(new URL("..", import.meta.url)), folder, {
      recursive: true,
    });
    const load = name =>
      import(pathToFileURL(join(folder, "tracked", name)).href);
    const other = await load("handler.ts");
    const effects = await load("effects.ts");
    assert.notEqual(other.operation, operation);
    const [mine, theirs] = [make(), other.operation()(key)];
    const answer = asked => other.handle(asked, () => succeed(11));
    // A clash ends the run, and no handler answers for the other operation.
    refused(runSyncExit(never(mine)(theirs("tea"))));
    refused(runSyncExit(answer(theirs)(mine("tea"))));
    const both = gen(function* () {
      return [yield* mine("tea"), yield* theirs("tea")];
    });
    const handled = answering(mine, 7)(answer(theirs)(both));
    assert.deepEqual(runSyncExit(handled), done([7, 11]));
    // Either copy handles an operation of the other, and runs its steps.
    assert.deepEqual(runSyncExit(answer(mine)(mine("tea"))), done(11));
    assert.deepEqual(runSyncExit(answering(theirs, 7)(theirs("tea"))), done(7));
    const work = effects.promise(async () => 5);
    assert.deepEqual(await runPromiseExit(work), done(5));
    let closed = 0;
    const finalizer = effects.addFinalizer(effects.sync(() => (closed += 1)));
    assert.deepEqual(runSyncExit(scoped(finalizer)), done(undefined));
    assert.equal(closed, 1);
  } finally {
    rmSync(folder, { recursive: true });
  }
});
