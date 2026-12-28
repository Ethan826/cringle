// Runs the same programs on the library.
import { fail } from "../../do/result.ts";
import { acquireRelease, promise, scoped, sync } from "../effects.ts";
import { isCleanupFailed, isDefect, isDone } from "../exit.ts";
import { CleanupError, ensuring } from "../exits.ts";
import { handle, operation } from "../handler.ts";
import { gen, succeed } from "../program.ts";
import { catchTag } from "../recover.ts";
import { runPromiseExit } from "../run.ts";
import { isFailure } from "../signals.ts";

const makeAsk = operation();
const ask = makeAsk(Symbol("ask"), "ask");
const stop = fail({ _tag: "Stop" });

const nameOf = error => {
  if (error instanceof CleanupError)
    return `cleanup(${error.errors.map(nameOf).join()})`;
  if (error.message === "Stop during cleanup") return "stop in cleanup";
  if (/^Unexpected request/.test(error.message)) return "refused";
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

export const actual = async (program, abortAt, mode) => {
  const log = [];
  const controller = new AbortController();
  let steps = 0;
  let abortedAt;
  const abort = () => {
    abortedAt ??= log.length;
    controller.abort("abort");
  };
  const work = (label, { error, opens }) => {
    log.push(label);
    steps += 1;
    const isAborting = steps === abortAt;
    if (isAborting && mode !== "late") abort();
    if (error !== undefined) {
      if (isAborting) abort();
      throw Error(error);
    }
    const open = () => opens && log.push(opens);
    return { isAborting, open };
  };
  const host = (id, label, options = {}) => {
    if (mode === "sync") return sync(() => work(label, options).open());
    return promise(async signal => {
      log.push(`start ${id}`);
      try {
        const { isAborting, open } = work(label, options);
        await null;
        if (isAborting && mode === "rejecting" && signal.aborted)
          throw id % 2 ? abortErrorFor(signal.reason) : signal.reason;
        open();
        if (isAborting && mode === "late") queueMicrotask(abort);
      } finally {
        log.push(`end ${id}`);
      }
    });
  };
  const release = (id, how) => () => {
    if (how === "unbuildable") {
      log.push(`build${id}`);
      throw Error(`build${id}`);
    }
    const error = how === "throws" ? `release${id}` : undefined;
    return host(id, `release${id}`, { error });
  };
  const compilers = {
    ret: () => succeed(undefined),
    io: ({ id }) => host(id, `io${id}`),
    throw: ({ id }) => host(id, `throw${id}`, { error: `e${id}` }),
    raise: ({ id }) =>
      gen(function* () {
        throw Error(`e${id}`);
      }),
    stop: () => stop,
    ask: () => ask(),
    seq: ({ id, first, second }) =>
      gen(function* () {
        yield* compile(first);
        log.push(`then${id}`);
        yield* compile(second);
      }),
    handle: ({ clause, body }) => {
      const answer = handle(ask, () => compile(clause));
      return answer(compile(body));
    },
    recover: ({ id, body, next }) => {
      const recovery = catchTag("Stop", () => {
        log.push(`recover${id}`);
        return compile(next);
      });
      return recovery(compile(body));
    },
    catch: ({ id, body, next }) =>
      gen(function* () {
        try {
          return yield* compile(body);
        } catch {
          log.push(`catch${id}`);
        }
        return yield* compile(next);
      }),
    finally: ({ id, body }) =>
      gen(function* () {
        try {
          return yield* compile(body);
        } finally {
          log.push(`finally${id}`);
        }
      }),
    ensuring: ({ body, cleanup }) => {
      const cleaned = ensuring(compile(cleanup));
      return cleaned(compile(body));
    },
    scoped: ({ body }) => scoped(compile(body)),
    acquire: ({ id, how }) => {
      const open = host(id, `opening${id}`, { opens: `open${id}` });
      return acquireRelease(open, release(id, how));
    },
    asking: ({ id, body }) =>
      gen(function* () {
        try {
          return yield* compile(body);
        } finally {
          log.push(`finally${id}`);
          yield* ask();
          log.push(`asked${id}`);
        }
      }),
  };
  const compile = node => compilers[node.type](node);

  const exit = await runPromiseExit(compile(program), controller.signal);
  const isFailed = isCleanupFailed(exit);
  return {
    log,
    primary: nameOfExit(isFailed ? exit.primary : exit),
    errors: isFailed ? exit.errors.map(nameOf) : [],
    steps,
    abortedAt,
  };
};
