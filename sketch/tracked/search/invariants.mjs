// Properties of one run, read from its events alone. They use neither the
// library's rules nor the oracle's, so they can catch a mistake that both share.
// F19 was such a mistake.

const idsIn = node =>
  typeof node === "object"
    ? [node.id, ...Object.values(node).flatMap(idsIn)]
    : [];
const nodesIn = node =>
  typeof node === "object"
    ? [node, ...Object.values(node).flatMap(nodesIn)]
    : [];
const isAsk = ({ type }) => type === "ask" || type === "asking";

/** The nodes that may run as cleanup, including handlers that cleanup asks. */
const cleanupIds = program => {
  const nodes = nodesIn(program);
  const cleanups = nodes.flatMap(({ cleanup }) => (cleanup ? [cleanup] : []));
  const isAsking = cleanups.flatMap(nodesIn).some(isAsk);
  const clauses = nodes.flatMap(({ clause }) => (clause ? [clause] : []));
  return new Set([...cleanups, ...(isAsking ? clauses : [])].flatMap(idsIn));
};
const split = event => {
  const [, kind, id] = /^(\D+)(\d+)$/.exec(event);
  return { kind, id: Number(id) };
};
const alwaysCleanup = new Set(["release", "build", "finally"]);

/** Lists what is wrong with a run, given its full log. */
export const problemsIn = (program, { log, abortedAt, primary }) => {
  const problems = [];
  const cleanup = cleanupIds(program);
  const isCleanup = ({ kind, id }) =>
    alwaysCleanup.has(kind) || cleanup.has(id);
  const events = log.map(split);

  // A step ends before anything else happens, so no two cleanups overlap.
  events.forEach(({ kind, id }, index) => {
    if (kind !== "start ") return;
    const end = events.findIndex(
      (event, at) => at > index && event.kind === "end " && event.id === id,
    );
    const between = events.slice(index + 1, end);
    const isStep = event => event.id === id && event.kind !== "start ";
    if (end < 0 || !between.every(isStep))
      problems.push(`step ${id} overlaps another`);
  });

  if (abortedAt !== undefined) {
    // The step that was running may open what it was opening. After that, only
    // cleanup.
    const isEdge = ({ kind }) => kind === "start " || kind === "end ";
    const running = events
      .slice(0, abortedAt)
      .findLast(event => !isEdge(event));
    const [next, ...others] = events
      .slice(abortedAt)
      .filter(event => !isEdge(event));
    const isOpened = next?.kind === "open" && next.id === running.id;
    for (const event of isOpened || !next ? others : [next, ...others])
      if (!isCleanup(event))
        problems.push(`${event.kind}${event.id} ran after the abort`);
    if (!isCleanup(running) && !/^(Cancelled|Defect)/.test(primary))
      problems.push(`${primary} hides the abort`);
  }

  const count = (kinds, id) =>
    events.filter(event => kinds.includes(event.kind) && event.id === id)
      .length;
  for (const id of new Set(events.map(event => event.id)))
    if (count(["open"], id) !== count(["release", "build"], id))
      problems.push(`resource ${id} was not released exactly once`);
  return problems;
};
