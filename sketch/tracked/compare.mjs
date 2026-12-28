// Optional probe of other libraries: who closes a file when the caller cancels?
// The libraries come from a folder that the caller supplies, and are never a
// dependency of this project. research/prior-art.md has the versions, the
// commands and the results. Run from this folder with node compare.mjs PATH.
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { inspect } from "node:util";
import { acquireRelease, promise, scoped } from "./effects.ts";
import { gen } from "./program.ts";
import { runPromiseExit } from "./run.ts";

/** Loads one file of a package. Some of them hide their files from require. */
const load = file =>
  import(pathToFileURL(resolve(process.argv[2], "node_modules", file)).href);
/** Gives the host time to run everything that is ready. */
const settle = async (turns = 20) => {
  for (let turn = 0; turn < turns; turn += 1)
    await new Promise(done => setImmediate(done));
};
const gate = () => Promise.withResolvers();

// Each adapter opens every file, waits for the body, and then writes.
const cringle = async ({ files, wait, write }, signal) =>
  runPromiseExit(
    scoped(
      gen(function* () {
        for (const file of files)
          yield* acquireRelease(promise(file.open), () => promise(file.close));
        yield* promise(wait);
        write();
      }),
    ),
    signal,
  );

const withEffect = async () => {
  const Effect = await load("effect/dist/Effect.js");
  return ({ files, wait, write }, signal) =>
    Effect.runPromiseExit(
      Effect.scoped(
        Effect.gen(function* () {
          for (const file of files)
            yield* Effect.acquireRelease(Effect.promise(file.open), () =>
              Effect.promise(file.close),
            );
          yield* Effect.promise(wait);
          write();
        }),
      ),
      { signal },
    );
};

const withEffection = async () => {
  const { resource, run, until } = await load("effection/esm/mod.js");
  const opened = file =>
    resource(function* (provide) {
      const handle = yield* until(file.open());
      try {
        yield* provide(handle);
      } finally {
        yield* until(file.close());
      }
    });
  return async ({ files, wait, write }, signal) => {
    const task = run(function* () {
      for (const file of files) yield* opened(file);
      yield* until(wait(signal));
      write();
    });
    const halted = gate();
    signal.addEventListener("abort", () => halted.resolve(task.halt()));
    const ended = task.catch(error => {
      if (signal.aborted) return halted.promise;
      throw error;
    });
    return Promise.race([halted.promise, ended]);
  };
};

const withAbortControllerX = async () => {
  const { spawn } = await load("abort-controller-x/lib/index.js");
  return ({ files, wait, write }, signal) =>
    spawn(signal, async (inner, { defer }) => {
      for (const file of files) {
        await file.open(inner);
        defer(() => file.close());
      }
      await wait(inner);
      write();
    });
};

const withYieldless = async () => {
  const { acquireResource } = await load("yieldless/dist/resource.js");
  const { runTaskGroup } = await load("yieldless/dist/task.js");
  const use = async ([file, ...rest], body) => {
    if (!file) return body();
    await using _open = await acquireResource(file.open, file.close);
    return await use(rest, body);
  };
  return ({ files, wait, write }, signal) =>
    runTaskGroup(
      group =>
        group.spawn(inner =>
          use(files, async () => {
            await wait(inner);
            write();
          }),
        ),
      { signal },
    );
};

const withCaf = async () => {
  const { CAF } = await load("caf/dist/esm/index.mjs");
  const use = function* (signal, [file, ...rest], body) {
    if (!file) return yield* body(signal);
    yield file.open(signal);
    try {
      return yield* use(signal, rest, body);
    } finally {
      yield file.close();
    }
  };
  return ({ files, wait, write }, signal) =>
    CAF(function* (inner) {
      yield* use(inner, files, function* () {
        yield wait(inner);
        write();
      });
    })(signal);
};

/** A stand-in for a file. Each step leaves a line in the log. */
const file = (name, log, { opening, closeFails = false } = {}) => ({
  open: async () => {
    log.push(`open ${name}`);
    await opening?.promise;
    log.push(`${name} is open`);
    return name;
  },
  close: async () => {
    log.push(`close ${name}`);
    await settle();
    if (closeFails) throw Error(`CLOSE-${name}`);
    log.push(`${name} is closed`);
  },
});

/** Runs one library through one case and returns the log. */
const observe = async (library, prepare) => {
  const log = [];
  const controller = new AbortController();
  const { files, wait, steps } = prepare(log);
  const program = {
    files,
    wait: async signal => {
      log.push("body waits");
      await wait(signal);
    },
    write: () => log.push("body writes"),
  };
  // SuppressedError hides the errors that it contains, so show hidden fields.
  const told = how => outcome => {
    const text = inspect(outcome, { depth: 8, showHidden: true });
    const seen = [...new Set(text.match(/(BODY|CLOSE|LATE)-?\w*/g) ?? [])];
    log.push(`caller told: ${how}${seen.length ? ` ${seen.join(" ")}` : ""}`);
  };
  library(program, controller.signal).then(told("result"), told("rejection"));
  await settle();
  for (const step of steps) {
    step(controller);
    await settle(100);
  }
  return log;
};

const cancel = log => controller => {
  log.push("CANCEL");
  controller.abort(Error("stop"));
};
/** Lets work that ignored the signal end, well or badly. */
const end = (log, finish) => () => {
  log.push("the work ends");
  finish();
};
const cases = {
  "control: nothing goes wrong": log => ({
    files: [file("a", log), file("b", log)],
    wait: async () => {},
    steps: [() => {}],
  }),
  "cancel while a file opens": log => {
    const opening = gate();
    return {
      files: [file("a", log, { opening })],
      wait: async () => {},
      steps: [cancel(log), () => opening.resolve()],
    };
  },
  "cancel while the body waits for work that ignores the signal": log => {
    const work = gate();
    return {
      files: [file("a", log)],
      wait: () => work.promise,
      steps: [cancel(log), end(log, work.resolve)],
    };
  },
  "the body fails and the close fails": log => ({
    files: [file("a", log, { closeFails: true })],
    wait: async () => {
      throw Error("BODY");
    },
    steps: [() => {}],
  }),
  "two closes fail": log => ({
    files: [
      file("a", log),
      file("b", log, { closeFails: true }),
      file("c", log, { closeFails: true }),
    ],
    wait: async () => {},
    steps: [() => {}],
  }),
  "after a cancel, the work fails for another reason": log => {
    const work = gate();
    return {
      files: [file("a", log)],
      wait: () => work.promise,
      steps: [cancel(log), end(log, () => work.reject(Error("LATE")))],
    };
  },
};

process.on("unhandledRejection", error => console.log("unhandled", error));
const libraries = {
  Cringle: cringle,
  Effect: await withEffect(),
  Effection: await withEffection(),
  "abort-controller-x": await withAbortControllerX(),
  Yieldless: await withYieldless(),
  CAF: await withCaf(),
};
for (const [name, prepare] of Object.entries(cases)) {
  console.log(`\n${name}`);
  for (const [library, run] of Object.entries(libraries))
    console.log(`  ${library}: ${(await observe(run, prepare)).join(", ")}`);
}
