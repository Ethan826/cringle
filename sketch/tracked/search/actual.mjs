// Runs the same programs on the library.
import { fail } from "../../do/result.ts";
import {
  acquireRelease,
  addFinalizer,
  promise,
  scoped,
  sync,
} from "../effects.ts";
import { isCleanupFailed, isDefect, isDone } from "../exit.ts";
import { CleanupError, ensuring } from "../exits.ts";
import { handle, operation } from "../handler.ts";
import { gen, succeed } from "../program.ts";
import { catchTag } from "../recover.ts";
import { runPromiseExit } from "../run.ts";
import { isFailure } from "../signals.ts";

const makeAsk = operation();
/** Two operations with one key. Most programs use only the first. */
const operations = [makeAsk("ask"), makeAsk("ask")];
const stop = fail({ _tag: "Stop" });

// Every tag that cannot be read throws this one error, so one program can throw
// it twice.
const tagError = Error("tag");
/** A stop whose tag can be read this many times before it throws. */
const stopWithTag = reads => {
  let left = reads;
  return fail({
    get _tag() {
      left -= 1;
      if (left < 0) throw tagError;
      return "Other";
    },
  });
};

const reason = "abort";
const nameOf = error => {
  if (error === reason) return reason;
  if (error instanceof CleanupError)
    return `cleanup(${error.errors.map(nameOf).join()})`;
  if (error.message === "Stop during cleanup") return "stop in cleanup";
  if (/^Unexpected request/.test(error.message)) return "refused";
  if (/finally ended early/.test(error.message)) return "ended early";
  if (/^No handler for a request: ask$/.test(error.message))
    return "unanswered";
  return error.message;
};
const nameOfExit = exit => {
  if (isDone(exit)) return "Done";
  if (isFailure(exit)) return "Failure";
  return isDefect(exit) ? `Defect ${nameOf(exit.error)}` : "Cancelled";
};

const abortErrorFor = reason =>
  Object.assign(Error("aborted", { cause: reason }), { name: "AbortError" });

/**
 * How steps wait and how the abort arrives.
 * - sync: steps use sync, and the abort comes during one.
 * - promise: steps use promise, and the abort comes during one.
 * - late: the abort comes after the step ends and before the program sees it.
 * - rejecting: the step rejects with an AbortError because of the abort.
 */
export const modes = ["sync", "promise", "late", "rejecting"];

const unseen = new Set([
  ...["start", "end", "enter", "leave"],
  ...["stop", "unread", "raise"],
  ...["request", "clause"],
]);
/** The events that the oracle also predicts, as text. */
export const logOf = events =>
  events
    .filter(({ kind }) => !unseen.has(kind))
    .map(({ kind, id }) => `${kind}${id}`);

export const actual = async (program, abortAt, mode) => {
  const events = [];
  const controller = new AbortController();
  let steps = 0;
  let made = 0;
  let abortedAt;
  const fresh = () => ++made;
  const abort = () => {
    abortedAt ??= events.length;
    controller.abort(reason);
  };
  const work = (event, { error, resource }) => {
    events.push(event);
    steps += 1;
    const isAborting = steps === abortAt;
    if (isAborting && (mode !== "late" || error !== undefined)) abort();
    if (error !== undefined) throw Error(error);
    const open = () => {
      const opened = resource && fresh();
      if (resource) events.push({ ...event, kind: "open", resource: opened });
      return opened;
    };
    return { isAborting, open };
  };
  const host = (event, options = {}) => {
    if (mode === "sync") return sync(() => work(event, options).open());
    return promise(async signal => {
      events.push({ ...event, kind: "start" });
      try {
        const { isAborting, open } = work(event, options);
        await null;
        if (isAborting && mode === "rejecting" && signal.aborted)
          throw event.id % 2 ? abortErrorFor(signal.reason) : signal.reason;
        const opened = open();
        if (isAborting && mode === "late") queueMicrotask(abort);
        return opened;
      } finally {
        events.push({ ...event, kind: "end" });
      }
    });
  };
  const release = (id, how) => resource => {
    const event = { id, region: "release", blocks: [], resource };
    if (how === "unbuildable") {
      events.push({ ...event, kind: "build" });
      throw Error(`build${id}`);
    }
    const error = how === "throws" ? `release${id}` : undefined;
    return host({ ...event, kind: "release" }, { error });
  };

  // The place is where a node runs: its region, the scope around it, and the
  // blocks of the library around it, from the outside in.
  const inBlock = (place, name) => ({
    ...place,
    blocks: [...place.blocks, name],
  });
  // The request says who asked and where, so that a clause can record it.
  // A plain finally asks in a region of its own, since it may ask after an exit
  // and be refused (rule 2). What answers it is still in the region of the place.
  const ask = ({ id, of = 0 }, place, region = place.region) =>
    gen(function* () {
      events.push({ kind: "request", id, of, ...place, region });
      return yield* operations[of]({ ...place, of });
    });
  const compilers = {
    ret: () => succeed(undefined),
    io: ({ id }, place) => host({ kind: "io", id, ...place }),
    throw: ({ id }, place) =>
      host({ kind: "throw", id, ...place }, { error: `e${id}` }),
    raise: ({ id }, place) =>
      gen(function* () {
        events.push({ kind: "raise", id, ...place });
        throw Error(`e${id}`);
      }),
    // The program throws the abort reason itself.
    reason: ({ id }, place) =>
      gen(function* () {
        events.push({ kind: "raise", id, ...place });
        throw reason;
      }),
    halt: ({ id }, place) =>
      gen(function* () {
        events.push({ kind: "halt", id, ...place });
        abort();
      }),
    stop: ({ id }, place) =>
      gen(function* () {
        events.push({ kind: "stop", id, ...place });
        return yield* stop;
      }),
    // Not a "stop" for the invariants, since a catch around the recovery may
    // take the error of the tag.
    unread: ({ id }, place) =>
      gen(function* () {
        events.push({ kind: "unread", id, ...place });
        return yield* stopWithTag(0);
      }),
    changes: ({ id }, place) =>
      gen(function* () {
        events.push({ kind: "unread", id, ...place });
        return yield* stopWithTag(1);
      }),
    ask: (node, place) => ask(node, place),
    acquire: ({ id, how }, place) => {
      const event = { kind: "opening", id, ...place };
      return acquireRelease(host(event, { resource: true }), release(id, how));
    },
    finalizer: ({ id, how }, place) =>
      gen(function* () {
        const resource = fresh();
        yield* addFinalizer(release(id, how)(resource));
        events.push({ kind: "open", id, ...place, resource });
      }),
    seq: ({ id, first, second }, place) =>
      gen(function* () {
        yield* compile(first, place);
        events.push({ kind: "then", id, ...place });
        yield* compile(second, place);
      }),
    // A clause runs in the region that asked and owns things where it stands.
    // Its errors go to the code that asked, so they may leave that finally.
    handle: ({ id, of = 0, clause, body }, place) => {
      const answer = handle(operations[of], asked => {
        events.push({ kind: "clause", id, ...asked });
        const { region, leaves } = asked;
        const inside = { ...place, region, leaves };
        return compile(clause, inBlock(inside, `clause ${fresh()}`));
      });
      return answer(compile(body, inBlock(place, `handle ${id} of ${of}`)));
    },
    recover: ({ id, body, next }, place) => {
      const recovery = catchTag("Stop", () => {
        events.push({ kind: "recover", id, ...place });
        return compile(next, inBlock(place, `next ${id}`));
      });
      return recovery(compile(body, inBlock(place, `recover ${id}`)));
    },
    catch: ({ id, body, next }, place) =>
      gen(function* () {
        try {
          return yield* compile(body, place);
        } catch {
          events.push({ kind: "catch", id, ...place });
        }
        return yield* compile(next, place);
      }),
    finally: ({ id, body }, place) =>
      gen(function* () {
        try {
          return yield* compile(body, place);
        } finally {
          events.push({ kind: "finally", id, ...place });
        }
      }),
    last: ({ id, body, last }, place) =>
      gen(function* () {
        try {
          return yield* compile(body, place);
        } finally {
          events.push({ kind: "finally", id, ...place });
          const region =
            place.region === "body" ? `last of ${id}` : place.region;
          // A throw in it may leave this finally, which stands in these blocks.
          const leaves = place.blocks;
          yield* compile(last, { ...place, region, leaves });
          events.push({ kind: "rest", id, ...place, region });
        }
      }),
    asking: ({ id, body }, place) =>
      gen(function* () {
        try {
          return yield* compile(body, place);
        } finally {
          events.push({ kind: "finally", id, ...place });
          yield* ask({ id }, place, `finally of ${id}`);
          events.push({ kind: "asked", id, ...place });
        }
      }),
    ensuring: ({ id, body, cleanup }, place) => {
      const region = `cleanup of ${id}`;
      const within = inBlock(place, `ensuring ${id}`);
      const cleaned = ensuring(compile(cleanup, { ...within, region }));
      return cleaned(compile(body, within));
    },
    scoped: ({ id, body }, place) =>
      gen(function* () {
        const scope = fresh();
        events.push({ kind: "enter", id, ...place, scope });
        try {
          const within = inBlock({ ...place, scope }, `scoped ${id}`);
          return yield* scoped(compile(body, within));
        } finally {
          events.push({ kind: "leave", id, ...place, scope });
        }
      }),
  };
  const compile = (node, place) => compilers[node.type](node, place);

  const source = compile(program, { region: "body", blocks: [] });
  const exit = await runPromiseExit(source, controller.signal);
  const isFailed = isCleanupFailed(exit);
  return {
    events,
    primary: nameOfExit(isFailed ? exit.primary : exit),
    errors: isFailed ? exit.errors.map(nameOf) : [],
    steps,
    abortedAt,
  };
};
