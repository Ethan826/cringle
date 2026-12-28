// An independent reading of the rules in docs/design.md. It evaluates a
// program as plain data, by recursion. It uses no generator and imports
// nothing from the library, so a mistake there cannot repeat here.

const ok = { kind: "ok" };
const stopped = target => ({ kind: "stop", target });
const thrown = error => ({ kind: "throw", error });
const canceled = { kind: "cancel" };
/** An error after an abort. It ends the run, and no catch sees it. */
const fatal = error => ({ kind: "fatal", error });

/** Runs a program, with an abort during host step number abortAt. */
export const expected = (program, abortAt) => {
  const log = [];
  const errors = [];
  let steps = 0;
  let aborted = false;

  // Work outside the program. A canceled program starts none, and an error
  // that meets an abort stays visible.
  const host = (label, error, env) => {
    if (aborted && !env.shielded) return canceled;
    log.push(label);
    steps += 1;
    if (steps === abortAt) aborted = true;
    if (error !== undefined)
      return aborted && !env.shielded ? fatal(error) : thrown(error);
    return settle(ok, env);
  };
  // Where the runner looks for an abort. An open may finish taking over what
  // its step returned. An error on its way out must not disappear.
  const settle = (outcome, env) => {
    if (!aborted || env.shielded || env.masked) return outcome;
    if (outcome.kind === "ok") return canceled;
    return outcome.kind === "throw" ? fatal(outcome.error) : outcome;
  };
  // A stop goes to the nearest recovery. If cleanup is in between, it is an
  // error at the step that stopped.
  const stop = env => {
    const frame = env.frames.find(({ kind }) => kind !== "block");
    if (frame?.kind === "cleanup") return thrown("stop in cleanup");
    return stopped(frame);
  };
  const cleanupEnv = env => ({
    ...env,
    shielded: true,
    masked: false,
    frames: [{ kind: "cleanup" }, ...env.frames],
  });
  // Cleanup errors are thrown after a success and listed beside another exit.
  const finish = (outcome, found, env) => {
    if (found.length === 0) return settle(outcome, env);
    if (outcome.kind !== "ok" || (aborted && !env.shielded && !env.masked)) {
      errors.push(...found);
      return settle(outcome, env);
    }
    return thrown(`cleanup(${found.join()})`);
  };
  const errorOf = outcome => (outcome.kind === "ok" ? [] : [outcome.error]);

  const release = ({ id, how }, env) => {
    if (how === "unbuildable") return thrown(`build${id}`);
    const error = how === "throws" ? `release${id}` : undefined;
    return host(`release${id}`, error, env);
  };
  const evaluators = {
    ret: () => ok,
    io: ({ id }, env) => host(`io${id}`, undefined, env),
    throw: ({ id }, env) => host(`throw${id}`, `e${id}`, env),
    raise: ({ id }) => thrown(`e${id}`),
    stop: (_, env) => stop(env),
    ask: (_, env) => {
      const { clause, outer } = env.handler;
      const outcome = evaluate(clause, {
        ...outer,
        shielded: env.shielded,
        masked: env.masked,
        frames: framesFor(env, outer),
      });
      return outcome;
    },
    seq: ({ id, first, second }, env) => {
      const outcome = evaluate(first, env);
      if (outcome.kind !== "ok") return outcome;
      log.push(`then${id}`);
      return evaluate(second, env);
    },
    handle: ({ clause, body }, env) =>
      evaluate(body, { ...env, handler: { clause, outer: env } }),
    recover: ({ id, body, next }, env) => {
      const frame = { kind: "recover" };
      const outcome = evaluate(body, {
        ...env,
        frames: [frame, ...env.frames],
      });
      if (outcome.kind !== "stop" || outcome.target !== frame) return outcome;
      if (settle(ok, env).kind !== "ok") return canceled;
      log.push(`recover${id}`);
      return evaluate(next, env);
    },
    catch: ({ id, body, next }, env) => {
      const outcome = evaluate(body, env);
      if (outcome.kind !== "throw") return outcome;
      log.push(`catch${id}`);
      return evaluate(next, env);
    },
    finally: ({ id, body }, env) => {
      const outcome = evaluate(body, env);
      log.push(`finally${id}`);
      return outcome;
    },
    ensuring: ({ body, cleanup }, env) => {
      const outcome = evaluate(body, env);
      const cleaned = evaluate(cleanup, cleanupEnv(env));
      return finish(outcome, errorOf(cleaned), env);
    },
    scoped: ({ body }, env) => {
      const owned = [];
      const outcome = evaluate(body, { ...env, owned });
      const results = owned
        .reverse()
        .flatMap(one => errorOf(release(one, cleanupEnv(env))));
      return finish(outcome, results, env);
    },
    acquire: ({ id, how, open }, env) => {
      const outcome = evaluate(open, { ...env, masked: true });
      if (outcome.kind === "ok") env.owned.push({ id, how });
      return settle(outcome, { ...env, masked: false });
    },
  };
  // A clause stops its caller, so recoveries inside the handler do not see it.
  // A cleanup around the step still does.
  const framesFor = (env, outer) => {
    const inside = env.frames.slice(0, env.frames.length - outer.frames.length);
    const isCleanup = ({ kind }) => kind === "cleanup";
    return [...inside.filter(isCleanup), ...outer.frames];
  };
  const evaluate = (node, env) => evaluators[node.type](node, env);

  const outcome = evaluate(program, {
    shielded: false,
    masked: false,
    frames: [],
    owned: [],
  });
  const exit = { ok: "Done", stop: "Failure", cancel: "Cancelled" };
  const primary = exit[outcome.kind] ?? `Defect ${outcome.error}`;
  return { log, primary, errors, steps };
};
