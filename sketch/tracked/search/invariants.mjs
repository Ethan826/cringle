// Properties of one run, read from its events alone. They use neither the
// library nor the oracle, nor the program that ran, so they can catch a mistake
// that the other two share. F19 was such a mistake.
//
// Each event has a kind and the id of its node. It also has the region it ran
// in, which is "body" or one cleanup, and the scope that owns what it opens.
// These are recorded while the program runs. One handler can serve both a body
// and a cleanup, so its place in the program does not tell.

const edges = new Set(["start", "end"]);
const isEdge = ({ kind }) => edges.has(kind);
const steps = new Set(["io", "throw", "opening"]);
const throwing = new Set(["throw", "raise"]);
/** What a program does next once a recovery or an answer lets it go on. */
const resuming = new Set(["recover", "asked"]);
const releasing = new Set(["release", "build"]);
const closing = new Set(["finally", "leave", ...releasing]);
const isBody = ({ region, kind }) => region === "body" && !closing.has(kind);
const nameOf = ({ kind, id }) => `${kind}${id}`;

const isWithin = (inner, outer) =>
  outer.every((block, index) => inner[index] === block);
/**
 * Leaves out what JavaScript may run after an exit (rule 1). A plain finally
 * threw while the program closed, and a catch took the error with no block of
 * the library between them. So only events inside the blocks that are around that
 * finally are left out. The oracle checks those.
 */
const withoutRestarts = events => {
  const throws = [];
  return events.filter(event => {
    const { kind, region, blocks, leaves } = event;
    if (throws.some(around => isWithin(blocks, around))) return false;
    if (kind === "raise" && /^last/.test(region)) throws.push(leaves);
    return true;
  });
};

/** A step ends before anything else happens, so no two of them overlap. */
const overlaps = events => {
  const problems = [];
  let current;
  for (const event of events) {
    if (current !== undefined && event.id !== current)
      problems.push(`${nameOf(event)} ran inside step ${current}`);
    if (event.kind === "start") current = event.id;
    if (event.kind === "end") current = undefined;
  }
  return current === undefined ? problems : [...problems, "a step never ended"];
};

/** After an abort the program's own code stops, and the exit shows it. */
const abortProblems = (events, abortedAt, primary) => {
  if (abortedAt === undefined) return [];
  const running = events.slice(0, abortedAt).findLast(event => !isEdge(event));
  const later = withoutRestarts(events.slice(abortedAt)).filter(
    event => !isEdge(event),
  );
  // Plain code that cancels its own run may go on until it asks for anything.
  if (running.kind === "halt")
    return later
      .filter(isBody)
      .filter(({ kind }) => steps.has(kind) || resuming.has(kind))
      .map(event => `${nameOf(event)} started after the abort`);
  // The step that was running may still open what it was opening.
  const [next] = later;
  const isOpened = next?.kind === "open" && next.id === running.id;
  const problems = later
    .slice(isOpened ? 1 : 0)
    .filter(isBody)
    .map(event => `${nameOf(event)} ran after the abort`);
  if (isBody(running) && !/^(Cancelled|Defect)/.test(primary))
    problems.push(`${primary} hides the abort`);
  return problems;
};

/** After a stop, a body goes on only in a recovery. */
const stopProblems = events =>
  events.flatMap((event, index) => {
    if (event.kind !== "stop" || event.region !== "body") return [];
    const next = withoutRestarts(events.slice(index + 1))
      .filter(isBody)
      .find(e => !isEdge(e));
    return next && next.kind !== "recover"
      ? [`${nameOf(next)} ran after ${nameOf(event)}`]
      : [];
  });

/**
 * Follows what each open scope owes. A resource goes to a scope that is open
 * and not yet releasing. A scope releases only while it is the innermost one,
 * newest first, does nothing else from then on, and owes nothing when it ends.
 */
const ownershipProblems = events => {
  const problems = [];
  const open = [];
  for (const event of events.filter(each => !isEdge(each))) {
    const { kind, scope, resource } = event;
    const innermost = open.at(-1);
    if (kind === "enter") open.push({ scope, owed: [], isReleasing: false });
    else if (kind === "open") {
      const owner = open.find(each => each.scope === scope);
      if (!owner || owner.isReleasing)
        problems.push(`${nameOf(event)} has no scope to own it`);
      else owner.owed.push(resource);
    } else if (releasing.has(kind)) {
      if (innermost?.owed.at(-1) !== resource)
        problems.push(`${nameOf(event)} is not the next release`);
      innermost?.owed.pop();
      if (innermost) innermost.isReleasing = true;
    } else if (kind === "leave") {
      if (innermost?.scope !== scope) problems.push("a scope left out of turn");
      if (innermost?.owed.length) problems.push("a scope left something open");
      open.pop();
    } else if (innermost?.isReleasing)
      problems.push(`${nameOf(event)} ran while its scope was releasing`);
  }
  return open.length ? [...problems, "a scope never ended"] : problems;
};

/**
 * A block catches the error of its body before its cleanup starts. So if the
 * exit lists that error and one from the cleanup, the body's comes first (F44).
 * An error that was thrown twice has no single place, so it is left out.
 */
const orderProblems = (events, errors) => {
  const throws = events.filter(({ kind }) => throwing.has(kind));
  const once = throws.filter(
    ({ id }) => throws.filter(each => each.id === id).length === 1,
  );
  const placeOf = ({ id }) => errors.indexOf(`e${id}`);
  const listed = once.filter(event => placeOf(event) >= 0);
  return listed.flatMap((late, index) => {
    const [, block] = /^cleanup of (\d+)$/.exec(late.region) ?? [];
    return listed
      .slice(0, index)
      .filter(
        early =>
          block !== undefined
          && early.region !== late.region
          && early.blocks.includes(`ensuring ${block}`)
          && placeOf(early) > placeOf(late),
      )
      .map(early => `e${late.id} is listed before e${early.id}`);
  });
};

/** The handlers of an operation around a place, from the outside in. */
const handlersAround = ({ of, blocks }) =>
  blocks.flatMap(block => {
    const [, handler, own] = /^handle (\d+) of (\d+)$/.exec(block) ?? [];
    return Number(own) === of ? [Number(handler)] : [];
  });
/**
 * The clause that runs belongs to the nearest handler of the operation that was
 * asked (rule 10). If the body asks and there is no such handler, no more of it
 * runs, in a recovery neither.
 */
const answerProblems = events =>
  events.flatMap((event, index) => {
    const nearest =
      event.of === undefined ? [] : handlersAround(event).slice(-1);
    if (event.kind === "clause" && nearest[0] !== event.id)
      return [`handler ${event.id} answered a request that is not its own`];
    if (event.kind !== "request" || event.region !== "body" || nearest.length)
      return [];
    const next = withoutRestarts(events.slice(index + 1))
      .filter(isBody)
      .find(each => !isEdge(each));
    return next ? [`${nameOf(next)} ran after ${nameOf(event)}`] : [];
  });

/** Lists what is wrong with a run. */
export const problemsIn = ({ events, abortedAt, primary, errors }) => [
  ...overlaps(events),
  ...abortProblems(events, abortedAt, primary),
  ...stopProblems(events),
  ...answerProblems(events),
  ...ownershipProblems(events),
  ...orderProblems(events, errors),
];
