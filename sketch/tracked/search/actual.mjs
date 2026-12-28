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
  return error.message;
};
const nameOfExit = exit => {
  if (isDone(exit)) return "Done";
  if (isFailure(exit)) return "Failure";
  return isDefect(exit) ? `Defect ${nameOf(exit.error)}` : "Cancelled";
};

export const actual = async (program, abortAt, isAsync) => {
  const log = [];
  const controller = new AbortController();
  let steps = 0;
  const host = (label, error) => {
    const work = () => {
      log.push(label);
      steps += 1;
      if (steps === abortAt) controller.abort("abort");
      if (error !== undefined) throw Error(error);
    };
    return isAsync ? promise(async () => work()) : sync(work);
  };
  const release = (id, how) => () => {
    if (how === "unbuildable") throw Error(`build${id}`);
    return host(`release${id}`, how === "throws" ? `release${id}` : undefined);
  };
  const compilers = {
    ret: () => succeed(undefined),
    io: ({ id }) => host(`io${id}`),
    throw: ({ id }) => host(`throw${id}`, `e${id}`),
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
    acquire: ({ id, how, open }) =>
      acquireRelease(compile(open), release(id, how)),
  };
  const compile = node => compilers[node.type](node);

  const exit = await runPromiseExit(compile(program), controller.signal);
  const isFailed = isCleanupFailed(exit);
  return {
    log,
    primary: nameOfExit(isFailed ? exit.primary : exit),
    errors: isFailed ? exit.errors.map(nameOf) : [],
    steps,
  };
};
