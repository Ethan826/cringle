// Runs on the prototype the programs that Export.lean wrote with the model's
// answer, and compares the work done, the exit and the cleanup errors.
// Usage: node compare.mjs NAME < RUNS
import { createInterface } from "node:readline";
import { fail } from "../../../../sketch/do/result.ts";
import {
  acquireRelease,
  addFinalizer,
  promise,
  scoped,
} from "../../../../sketch/tracked/effects.ts";
import { isCleanupFailed } from "../../../../sketch/tracked/exit.ts";
import { ensuring } from "../../../../sketch/tracked/exits.ts";
import { handle, operation } from "../../../../sketch/tracked/handler.ts";
import { gen, succeed } from "../../../../sketch/tracked/program.ts";
import { catchTag } from "../../../../sketch/tracked/recover.ts";
import { runPromiseExit } from "../../../../sketch/tracked/run.ts";
import { isFailure } from "../../../../sketch/tracked/signals.ts";
import { codeOf, nameOf, nameOfExit } from "./names.mjs";

const ask = operation()("ask");
// Another operation, although its key has the same text (rule 10).
const other = operation()("ask");
const sizeOf = ([type, ...rest]) =>
  1
  + (type === "handle" || type === "handleOther"
    ? sizeOf(rest[1])
    : type === "acquire"
      ? 0
      : rest.reduce((sum, one) => sum + sizeOf(one), 0));
// Passes everything on, and gives each stop an error whose tag throws.
/** One object, since the runner compares errors by identity (F51). */
const tagError = Error("e9");
const unreadable = program => ({
  [Symbol.iterator]() {
    const inner = program[Symbol.iterator]();
    const change = step =>
      step.done || !isFailure(step.value)
        ? step
        : {
            done: false,
            value: {
              _tag: "Failure",
              error: {
                get _tag() {
                  throw tagError;
                },
              },
            },
          };
    return {
      next: v => change(inner.next(v)),
      throw: e => change(inner.throw(e)),
      return: v => change(inner.return(v)),
      [Symbol.iterator]() {
        return this;
      },
    };
  },
});
const runOne = async ({ program, isBare, abortAt, mode }) => {
  const controller = new AbortController();
  const reason = Error("abort");
  const log = [];
  let steps = 0;
  const work = (n, error) =>
    promise(async signal => {
      log.push(`s${n}`);
      if (log.length > 3000) throw Error("the prototype runs on");
      steps += 1;
      const own = steps;
      const isAborting = steps === abortAt;
      if (isAborting) controller.abort(reason);
      if (error) throw Error(error);
      if (isAborting && mode === "rejecting" && signal.aborted)
        throw signal.reason;
      return own;
    });
  const compile = ([type, a, b], n) => {
    const later = () => compile(b, n + 1 + sizeOf(a));
    const line = () => log.push(`c${n}`);
    const got = (value, at = n) => {
      if (log.length > 6000) throw Error("the prototype runs on");
      log.push(`c${at}=${value ?? 0}`);
    };
    switch (type) {
      case "ret":
        return succeed(n);
      case "io":
        return work(n);
      case "fails":
        return work(n, `e${n}`);
      case "reason":
        return gen(function* () {
          throw reason;
        });
      case "raise":
        return gen(function* () {
          throw Error(`e${n}`);
        });
      case "halt":
        return gen(function* () {
          log.push(`h${n}`);
          controller.abort(reason);
        });
      case "stop":
        return fail({ _tag: "Stop", n });
      case "ask":
        return ask(n);
      case "askOther":
        return other(n);
      case "acquire":
        return acquireRelease(work(n), value =>
          gen(function* () {
            got(value);
            yield* work(n, a && `e${n}`);
          }),
        );
      case "works":
        return gen(function* () {
          yield* work(n);
          line();
        });
      case "raisesTag":
        return gen(function* () {
          throw tagError;
        });
      case "forges":
        return gen(function* () {
          throw Error("refused");
        });
      case "finalizer":
        return addFinalizer(compile(a, n + 1));
      case "unread":
        return catchTag("Stop", () => later())(
          gen(function* () {
            return yield* unreadable(compile(a, n + 1));
          }),
        );
      case "early":
        return gen(function* () {
          try {
            throw Error(`e${n}`);
          } finally {
            for (;;) {
              try {
                yield* fail({ _tag: "Stop", n });
              } finally {
                yield* compile(a, n + 1);
                break;
              }
            }
          }
        });
      case "goesOn":
      case "goesOnIo":
        return gen(function* () {
          for (;;) {
            try {
              if (type === "goesOn") yield* fail({ _tag: "Stop", n });
              else yield* work(n);
            } finally {
              line();
              break;
            }
          }
          got(yield* compile(a, n + 1));
          return yield* later();
        });
      case "seq":
        return gen(function* () {
          got(yield* compile(a, n + 1));
          return yield* later();
        });
      case "loop":
        return gen(function* () {
          for (;;) yield* compile(a, n + 1);
        });
      case "recover":
        return catchTag("Stop", error => {
          got(error.n);
          return later();
        })(compile(a, n + 1));
      case "catch":
        return gen(function* () {
          try {
            return yield* compile(a, n + 1);
          } catch (error) {
            got(codeOf(error));
          }
          return yield* later();
        });
      case "finally":
        return gen(function* () {
          try {
            return yield* compile(a, n + 1);
          } finally {
            line();
            yield* later();
          }
        });
      case "jump":
        return gen(function* () {
          try {
            yield* compile(a, n + 1);
          } finally {
            line();
            return yield* later();
          }
        });
      case "ensuring":
        return ensuring(later())(compile(a, n + 1));
      case "scoped":
        return scoped(compile(a, n + 1));
      case "handle":
      case "handleOther":
        return handle(type === "handle" ? ask : other, value =>
          gen(function* () {
            got(value);
            return yield* compile(a, n + 500);
          }),
        )(compile(b, n + 1));
    }
  };
  const compiled = compile(program, 1);
  const closed = () =>
    scoped(
      handle(ask, value =>
        gen(function* () {
          log.push(`c999=${value}`);
          return value + 1;
        }),
      )(compiled),
    );
  const whole = isBare ? compiled : closed();
  const exit = await runPromiseExit(whole, controller.signal);
  const failed = isCleanupFailed(exit);
  return {
    log,
    primary: nameOfExit(failed ? exit.primary : exit),
    errors: failed ? exit.errors.map(nameOf) : [],
  };
};

const parts = ["log", "primary", "errors"];
const isSame = (want, got) =>
  parts.every(key => JSON.stringify(want[key]) === JSON.stringify(got[key]));
const shown = ({ log, primary, errors }) => `${log}; ${primary}; ${errors}`;
const [, , name] = process.argv;
let runs = 0;
const different = [];
for await (const line of createInterface({ input: process.stdin })) {
  const want = JSON.parse(line);
  const got = await runOne(want);
  runs += 1;
  if (!isSame(want, got)) different.push({ want, got });
}
console.log(`compared ${name}: ${runs} runs, ${different.length} differ`);
for (const { want, got } of different.slice(0, 5)) {
  console.log(`${JSON.stringify(want.program)} abort at ${want.abortAt}`);
  console.log(`  model:     ${shown(want)}\n  prototype: ${shown(got)}`);
}
process.exitCode = different.length || !runs ? 1 : 0;
