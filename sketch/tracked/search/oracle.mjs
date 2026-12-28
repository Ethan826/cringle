// An independent reading of the rules in docs/design.md. It evaluates a
// program as plain data, by recursion. It uses no generator and imports
// nothing from the library, so a mistake there cannot repeat here. A mistake in
// the reading can. invariants.mjs exists for that.

const ok = { kind: "ok" };
const stopped = target => ({ kind: "stop", target });
const thrown = error => ({ kind: "throw", error });
const canceled = { kind: "cancel" };
/** An error after an abort. It ends the run, and no catch sees it. */
const fatal = error => ({ kind: "fatal", error });

/**
 * Runs a program with an abort during host step number abortAt. If isRejecting,
 * that step fails because of the abort instead of finishing.
 */
export const expected = (program, abortAt, isRejecting = false) => {
  const log = [];
  const errors = [];
  let steps = 0;
  let aborted = false;

  const isCanceled = env => aborted && !env.shielded;
  // One step outside the program. A canceled program starts none. What the step
  // opened is owned before anyone looks for an abort.
  const host = (label, env, { error, own = () => {} } = {}) => {
    if (isCanceled(env)) return canceled;
    log.push(label);
    steps += 1;
    if (steps === abortAt) aborted = true;
    if (error !== undefined)
      return isCanceled(env) ? fatal(error) : thrown(error);
    if (steps === abortAt && isRejecting && !env.shielded) return canceled;
    own();
    return settle(ok, env);
  };
  // Where the runner looks for an abort. An error on its way out must not
  // disappear.
  const settle = (outcome, env) => {
    if (!isCanceled(env)) return outcome;
    if (outcome.kind === "ok") return canceled;
    return outcome.kind === "throw" ? fatal(outcome.error) : outcome;
  };
  // A stop goes to the nearest recovery. If cleanup is in between, it is an
  // error at the step that stopped.
  const stop = env => {
    const [frame] = env.frames;
    return frame?.kind === "cleanup"
      ? thrown("stop in cleanup")
      : stopped(frame);
  };
  const cleanupEnv = env => ({
    ...env,
    shielded: true,
    frames: [{ kind: "cleanup" }, ...env.frames],
  });
  // Cleanup errors are thrown after a success and listed beside another exit.
  const finish = (outcome, found, env) => {
    if (found.length === 0) return settle(outcome, env);
    if (outcome.kind === "ok" && !isCanceled(env))
      return thrown(`cleanup(${found.join()})`);
    errors.push(...found);
    return settle(outcome, env);
  };
  const errorOf = outcome => (outcome.kind === "ok" ? [] : [outcome.error]);

  const release = ({ id, how }, env) => {
    if (how === "unbuildable") {
      log.push(`build${id}`);
      return thrown(`build${id}`);
    }
    const error = how === "throws" ? `release${id}` : undefined;
    return host(`release${id}`, env, { error });
  };
  // A clause stops its caller, so recoveries inside the handler do not see it.
  // A cleanup around the step still does.
  const framesFor = (env, outer) => {
    const inside = env.frames.slice(0, env.frames.length - outer.frames.length);
    const isCleanup = ({ kind }) => kind === "cleanup";
    return [...inside.filter(isCleanup), ...outer.frames];
  };
  const ask = env => {
    const { clause, outer } = env.handler;
    const { shielded } = env;
    const frames = framesFor(env, outer);
    return evaluate(clause, { ...outer, shielded, frames });
  };
  const evaluators = {
    ret: () => ok,
    io: ({ id }, env) => host(`io${id}`, env),
    throw: ({ id }, env) => host(`throw${id}`, env, { error: `e${id}` }),
    raise: ({ id }) => thrown(`e${id}`),
    // Plain code that cancels its own run goes on until the next check.
    halt: ({ id }) => {
      log.push(`halt${id}`);
      aborted = true;
      return ok;
    },
    stop: (_, env) => stop(env),
    ask: (_, env) => ask(env),
    acquire: ({ id, how }, env) => {
      const own = () => {
        log.push(`open${id}`);
        env.owned.push({ id, how });
      };
      return host(`opening${id}`, env, { own });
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
      const frames = [frame, ...env.frames];
      const outcome = evaluate(body, { ...env, frames });
      if (outcome.kind !== "stop" || outcome.target !== frame) return outcome;
      if (isCanceled(env)) return canceled;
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
    // The program still runs while an exception passes, so it may ask. Once
    // the program is being closed it may not.
    asking: ({ id, body }, env) => {
      const outcome = evaluate(body, env);
      log.push(`finally${id}`);
      if (outcome.kind !== "ok" && outcome.kind !== "throw") {
        errors.push("refused");
        return outcome;
      }
      const answer = ask(env);
      if (answer.kind !== "ok") return answer;
      log.push(`asked${id}`);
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
  };
  const evaluate = (node, env) => evaluators[node.type](node, env);

  const outcome = evaluate(program, { shielded: false, frames: [], owned: [] });
  const exit = { ok: "Done", stop: "Failure", cancel: "Cancelled" };
  const primary = exit[outcome.kind] ?? `Defect ${outcome.error}`;
  return { log, primary, errors, steps };
};
