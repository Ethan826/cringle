// What the library assumes about JavaScript and the host. Each case has a
// control, a nearby program where the answer must differ. If an engine changes
// one of these, the proofs and the search no longer describe the library.
import assert from "node:assert/strict";
import { once, EventEmitter } from "node:events";
import { readFile } from "node:fs/promises";
import { test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

/** A caller around a helper that yields while it closes. */
const nested = () => {
  const events = [];
  const helper = function* () {
    try {
      yield "stop";
    } finally {
      yield "cleanup";
      events.push("cleaned");
    }
  };
  const caller = function* () {
    try {
      yield* helper();
      events.push("caller resumed");
    } finally {
      events.push("caller closed");
    }
  };
  const iterator = caller();
  iterator.next();
  return { events, iterator };
};

test("P1: a closing helper that ends after next resumes its caller", () => {
  const { events, iterator } = nested();
  assert.equal(iterator.return().value, "cleanup");
  iterator.next();
  assert.deepEqual(events, ["cleaned", "caller resumed", "caller closed"]);
  // Control. The second return keeps the caller closed.
  const control = nested();
  control.iterator.return();
  control.iterator.return();
  assert.deepEqual(control.events, ["caller closed"]);
});

test("P2: return runs every finally from the inside out", () => {
  const events = [];
  const body = function* () {
    try {
      try {
        yield;
      } finally {
        events.push("inner");
      }
    } finally {
      events.push("outer");
    }
  };
  const started = body();
  started.next();
  started.return();
  assert.deepEqual(events.splice(0), ["inner", "outer"]);
  // Control. A generator that has not started has nothing to run.
  body().return();
  assert.deepEqual(events, []);
});

test("P3: throw raises the error at the suspended yield", () => {
  const boom = Error("boom");
  const body = function* () {
    try {
      yield;
    } catch (error) {
      return error;
    }
  };
  const started = body();
  started.next();
  assert.equal(started.throw(boom).value, boom);
  // Control. Before the first yield no catch sees it.
  assert.throws(() => body().throw(boom), boom);
});

test("P4: a throw in finally replaces the exit and a catch resumes", () => {
  const run = cleanup => {
    const events = [];
    const body = function* () {
      try {
        try {
          yield;
        } finally {
          cleanup();
        }
      } catch {
        events.push("caught");
      }
      events.push("resumed");
    };
    const started = body();
    started.next();
    started.return();
    return events;
  };
  const throwing = () => {
    throw Error("cleanup");
  };
  assert.deepEqual(run(throwing), ["caught", "resumed"]);
  assert.deepEqual(
    run(() => {}),
    [],
  );
});

test("P5: a signal keeps its first reason", () => {
  const controller = new AbortController();
  controller.abort("first");
  controller.abort("second");
  assert.equal(controller.signal.reason, "first");
  const control = new AbortController();
  control.abort("second");
  assert.equal(control.signal.reason, "second");
});

test("P6: host waits reject with an AbortError caused by the reason", async () => {
  const waits = {
    timers: signal => sleep(5000, undefined, { signal }),
    events: signal => once(new EventEmitter(), "never", { signal }),
    files: signal => readFile(import.meta.filename, { signal }),
  };
  for (const [name, wait] of Object.entries(waits)) {
    const controller = new AbortController();
    const reason = Error("left");
    const pending = wait(controller.signal);
    controller.abort(reason);
    await assert.rejects(pending, error => {
      assert.equal(error.name, "AbortError", name);
      assert.equal(error.cause, reason, name);
      assert.notEqual(error, reason, name);
      return true;
    });
  }
  // Control. An ordinary failure is not an AbortError.
  await assert.rejects(readFile("no such file"), { code: "ENOENT" });
});

test("P8: reading a thrown value can run code and throw", () => {
  class Hostile extends Error {
    get name() {
      throw Error("name was read");
    }
  }
  const { proxy, revoke } = Proxy.revocable({}, {});
  revoke();
  assert.throws(() => new Hostile().name, /name was read/);
  assert.throws(() => proxy instanceof Error, TypeError);
  // Control. An ordinary error can be read.
  assert.equal(Error("plain").name, "Error");
});

test("P7: work that has fulfilled can still be canceled before its reader", async () => {
  const controller = new AbortController();
  const fulfilled = Promise.resolve("value");
  const seen = fulfilled.then(() => controller.signal.aborted);
  controller.abort();
  assert.equal(await seen, true);
  // Control. An abort after the reader comes too late.
  const later = new AbortController();
  const early = await fulfilled.then(() => later.signal.aborted);
  later.abort();
  assert.equal(early, false);
});
