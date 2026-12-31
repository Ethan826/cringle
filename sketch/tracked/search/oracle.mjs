// An independent reading of the rules in docs/design.md. It evaluates a
// program as plain data, by recursion. It uses no generator and imports
// nothing from the library, so a mistake there cannot repeat here. A mistake in
// the reading can. invariants.mjs exists for that.

const ok = { kind: "ok" };
const stopped = target => ({ kind: "stop", target });
const thrown = (error, at) => ({ kind: "throw", error, at });
const canceled = { kind: "cancel" };
/** The plain finally of a closing program that cannot go on. */
const cut = { kind: "cut" };
/**
 * A plain finally of a closing program threw. JavaScript then passes the error
 * on in place of the close, which was `was`, until a catch or a block of the
 * library takes it (rule 1, F8 and F41).
 */
const replaced = ({ error, at }, was) => ({ kind: "replaced", error, at, was });
const isClosed = ({ kind }) => kind !== "ok" && kind !== "throw";
/** An error after an abort. It ends the run, and no catch sees it. */
const fatal = error => ({ kind: "fatal", error });

/**
 * Runs a program with an abort during host step number abortAt. If isRejecting,
 * that step fails because of the abort instead of finishing.
 */
export const expected = (program, abortAt, isRejecting = false) => {
  const log = [];
  const found = [];
  let clock = 0;
  const tick = () => ++clock;
  // An error keeps the time when a block first caught it. A block around that
  // one catches it later, which changes nothing (F44).
  const noticed = outcome =>
    outcome.kind === "throw"
      ? thrown(outcome.error, outcome.at ?? tick())
      : outcome;
  // Lists an error at the moment when the library catches it.
  const list = (error, at = tick()) => {
    found.push({ error, at });
  };
  const refuse = () => {
    list("refused");
    return cut;
  };
  let steps = 0;
  let aborted = false;

  const isCanceled = env => aborted && !env.shielded;
  // One step outside the program. A canceled program starts none. What the step
  // opened is owned before anyone looks for an abort.
  const host = (label, env, { error, own = () => {} } = {}) => {
    if (env.closing) return refuse();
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
    if (frame?.kind === "closing") return refuse();
    return frame?.kind === "cleanup"
      ? thrown("stop in cleanup")
      : stopped(frame);
  };
  // A block of the library lists such an error and goes on closing.
  const inBlock = (node, env) => {
    const outcome = evaluate(node, env);
    if (outcome.kind !== "replaced") return outcome;
    list(outcome.error, outcome.at);
    return outcome.was;
  };
  const cleanupEnv = env => ({
    ...env,
    shielded: true,
    closing: undefined,
    frames: [{ kind: "cleanup" }, ...env.frames],
  });
  // The plain finally of a closing program. It may use only the handlers and
  // scopes that it makes itself, and nobody looks for an abort there.
  const closingEnv = env => ({
    ...env,
    shielded: true,
    closing: { handler: env.handler, owned: env.owned },
    frames: [{ kind: "closing" }, ...env.frames],
  });
  // Cleanup errors are thrown after a success and listed beside another exit.
  // In the finally of a closing program, all of them are listed, and the finally
  // ends there. A block that was closed there itself has said why already.
  const finish = (ended, cleanups, env) => {
    const outcome = noticed(ended);
    const parts = cleanups.flatMap(cleanup => {
      const cleaned = cleanup();
      return cleaned.kind === "ok"
        ? []
        : [{ error: cleaned.error, at: cleaned.at ?? tick() }];
    });
    const isDone = outcome.kind === "ok";
    const failure = `cleanup(${parts.map(({ error }) => error).join()})`;
    if (!isDone || isCanceled(env)) found.push(...parts);
    if (env.closing && !isClosed(outcome)) {
      if (!isDone) list(outcome.error, outcome.at);
      else if (parts.length) list(failure);
      list("ended early");
      return cut;
    }
    return isDone && parts.length && !isCanceled(env)
      ? thrown(failure)
      : settle(outcome, env);
  };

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
  // Nobody answers (rule 10). In cleanup it is an error at the step that asked.
  // Elsewhere it ends the run, and no catch sees it.
  const unanswered = env => {
    if (env.shielded) return thrown("unanswered");
    return aborted ? canceled : fatal("unanswered");
  };
  // The nearest handler of the same operation answers. A handler of another one
  // changes nothing, also if both operations have the same key.
  const ask = (env, of = 0) => {
    const isOutside = handler =>
      env.closing !== undefined && handler === env.closing.handler;
    let { handler } = env;
    while (handler && !isOutside(handler) && handler.of !== of)
      handler = handler.outer.handler;
    if (isOutside(handler)) return refuse();
    if (!handler) return unanswered(env);
    const { clause, outer } = handler;
    const { shielded } = env;
    const frames = framesFor(env, outer);
    const closing = env.closing && outer.closing;
    const answer = inBlock(clause, { ...outer, shielded, closing, frames });
    // The end of each clause is a checkpoint, also if it took no step or threw
    // (rule 8). An error on its way is kept.
    return settle(answer, env);
  };
  const evaluators = {
    ret: () => ok,
    io: ({ id }, env) => host(`io${id}`, env),
    throw: ({ id }, env) => host(`throw${id}`, env, { error: `e${id}` }),
    raise: ({ id }) => thrown(`e${id}`),
    reason: () => thrown("abort"),
    // Plain code that cancels its own run goes on until the next check.
    halt: ({ id }) => {
      log.push(`halt${id}`);
      aborted = true;
      return ok;
    },
    stop: (_, env) => stop(env),
    // Only a recovery reads the tag. Without one, this is a stop like any other.
    unread: (_, env) => ({ ...stop(env), isUnread: true }),
    changes: (_, env) => ({ ...stop(env), isUnread: true }),
    ask: ({ of }, env) => ask(env, of),
    acquire: ({ id, how }, env) => {
      const own = () => {
        log.push(`open${id}`);
        env.owned.push({ id, how });
      };
      return host(`opening${id}`, env, { own });
    },
    finalizer: ({ id, how }, env) => {
      if (env.closing?.owned === env.owned) return refuse();
      log.push(`open${id}`);
      env.owned.push({ id, how });
      return ok;
    },
    seq: ({ id, first, second }, env) => {
      const outcome = evaluate(first, env);
      if (outcome.kind !== "ok") return outcome;
      log.push(`then${id}`);
      return evaluate(second, env);
    },
    handle: ({ of = 0, clause, body }, env) =>
      inBlock(body, { ...env, handler: { of, clause, outer: env } }),
    recover: ({ id, body, next }, env) => {
      const frame = { kind: "recover" };
      const frames = [frame, ...env.frames];
      const outcome = inBlock(body, { ...env, frames });
      if (outcome.kind !== "stop" || outcome.target !== frame) return outcome;
      // The program has closed. Now the error of the tag is thrown (rule 9).
      if (outcome.isUnread) return finish(thrown("tag"), [], env);
      if (env.closing) {
        list("ended early");
        return cut;
      }
      if (isCanceled(env)) return canceled;
      log.push(`recover${id}`);
      return inBlock(next, env);
    },
    catch: ({ id, body, next }, env) => {
      const outcome = evaluate(body, env);
      const { kind, was } = outcome;
      if (kind !== "throw" && kind !== "replaced") return outcome;
      log.push(`catch${id}`);
      if (kind === "throw") return evaluate(next, env);
      // Only the generator with the catch goes on. Its callers stay closed.
      const ended = evaluate(next, closingEnv(env));
      const isThrown = ended.kind === "throw" || ended.kind === "replaced";
      return isThrown ? replaced(ended, was) : was;
    },
    finally: ({ id, body }, env) => {
      const outcome = evaluate(body, env);
      log.push(`finally${id}`);
      return outcome;
    },
    // JavaScript runs it as ordinary code unless the program is being closed.
    last: ({ id, body, last }, env) => {
      const outcome = evaluate(body, env);
      log.push(`finally${id}`);
      const after = isClosed(outcome) ? closingEnv(env) : env;
      const ended = evaluate(last, after);
      if (ended.kind === "ok") log.push(`rest${id}`);
      if (ended.kind === "ok" || !isClosed(outcome))
        return ended.kind === "ok" ? outcome : ended;
      const was = outcome.was ?? outcome;
      const isThrown = ended.kind === "throw" || ended.kind === "replaced";
      return isThrown ? replaced(ended, was) : was;
    },
    // The program still runs while an exception passes, so it may ask. Once
    // the program is being closed it may not.
    asking: ({ id, body }, env) => {
      const outcome = evaluate(body, env);
      log.push(`finally${id}`);
      if (isClosed(outcome)) {
        list("refused");
        return outcome.was ?? outcome;
      }
      const answer = ask(env);
      if (answer.kind !== "ok") return answer;
      log.push(`asked${id}`);
      return outcome;
    },
    ensuring: ({ body, cleanup }, env) => {
      const outcome = inBlock(body, env);
      return finish(outcome, [() => evaluate(cleanup, cleanupEnv(env))], env);
    },
    scoped: ({ body }, env) => {
      const owned = [];
      const outcome = inBlock(body, { ...env, owned });
      const releases = owned
        .reverse()
        .map(one => () => release(one, cleanupEnv(env)));
      return finish(outcome, releases, env);
    },
  };
  const evaluate = (node, env) => evaluators[node.type](node, env);

  const outcome = inBlock(program, { shielded: false, frames: [], owned: [] });
  const exit = { ok: "Done", stop: "Failure", cancel: "Cancelled" };
  const isReason = aborted && outcome.error === "abort";
  const primary = isReason
    ? "Cancelled"
    : (exit[outcome.kind] ?? `Defect ${outcome.error}`);
  const errors = found.sort((a, b) => a.at - b.at).map(({ error }) => error);
  return { log, primary, errors, steps };
};
