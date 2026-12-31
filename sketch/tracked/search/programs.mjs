// Every program up to a size, as plain data. Each node counts as one, and so
// does a release. The bounds and what they leave out are in README.md.

const leaf = type => ({ type });
const acquire = how => ({ type: "acquire", how });
/** A request of one of two operations that have the same key (rule 10). */
const askOf = of => ({ type: "ask", of });
const clauses = {
  works: leaf("io"),
  // Answers without a step, so only the answer itself is a checkpoint (F46).
  answers: leaf("ret"),
  throws: leaf("throw"),
  // Throws without a step, so only the end of the clause is a checkpoint (F50).
  raises: leaf("raise"),
  // The same, and the run is canceled just before.
  cancels: { type: "seq", first: leaf("halt"), second: leaf("raise") },
  stops: leaf("stop"),
  opens: acquire("works"),
  // Fails in its own plain finally, also while it is being closed (F39).
  failsLast: { type: "last", body: leaf("io"), last: leaf("raise") },
};
const wrap = {
  scoped: body => ({ type: "scoped", body }),
  finally: body => ({ type: "finally", body }),
  asking: body => ({ type: "asking", body }),
  handle: clause => body => ({ type: "handle", clause, body }),
};
const join = {
  seq: (first, second) => ({ type: "seq", first, second }),
  recover: (body, next) => ({ type: "recover", body, next }),
  catch: (body, next) => ({ type: "catch", body, next }),
  ensuring: (body, cleanup) => ({ type: "ensuring", body, cleanup }),
};
// A plain finally that runs a whole program.
const failing = { type: "last", body: leaf("io"), last: leaf("raise") };
const last = (body, after) => ({ type: "last", body, last: after });
// A recovery and a catch that go on with nothing count as one, so that small
// programs can have several.
const recovered = body => join.recover(body, leaf("ret"));
const caught = body => join.catch(body, leaf("ret"));
const finalizer = how => ({ type: "finalizer", how });
const { failsLast, ...plainClauses } = clauses;
const handleOf = (of, clause) => body => ({ type: "handle", of, clause, body });

/**
 * Wide has every kind of node but five. Deep has few, so it reaches larger
 * programs. Closing has those three: a program inside a plain finally, a
 * release without an open, and a throw of the abort reason. Tags has the other
 * two: a stop whose tag throws, and one whose tag throws at the second read.
 * Operations has requests of two operations with one key. The handler around
 * every program answers only the first, so a request of the second may have none.
 */
export const grammars = {
  wide: {
    leaves: [
      ...["ret", "io", "throw", "raise", "halt", "stop", "ask"].map(leaf),
      ...["works", "throws", "unbuildable"].map(acquire),
    ],
    unary: [
      wrap.scoped,
      wrap.finally,
      wrap.asking,
      ...Object.values(plainClauses).map(wrap.handle),
    ],
    binary: Object.values(join),
  },
  deep: {
    leaves: [...["ret", "io", "stop", "ask"].map(leaf), acquire("works")],
    unary: [wrap.scoped, wrap.handle(clauses.stops)],
    binary: [join.seq, join.recover, join.ensuring],
  },
  closing: {
    leaves: [
      ...["ret", "io", "raise", "reason", "stop", "ask"].map(leaf),
      finalizer("throws"),
      // As one leaf, so that small programs have it inside every wrapper.
      failing,
    ],
    // A handler without a step also runs inside a closing finally (F47).
    unary: [
      wrap.scoped,
      ...[failsLast, clauses.answers, clauses.raises].map(wrap.handle),
    ],
    binary: [last, ...Object.values(join)],
  },
  tags: {
    leaves: ["ret", "io", "raise", "stop", "unread", "changes"].map(leaf),
    unary: [wrap.scoped, recovered, caught],
    binary: [last, join.seq, join.ensuring],
  },
  operations: {
    leaves: [...["ret", "io", "halt", "stop"].map(leaf), askOf(0), askOf(1)],
    // A clause takes a step, or asks for the other operation.
    unary: [
      ...[0, 1].map(of => handleOf(of, clauses.works)),
      ...[0, 1].map(of => handleOf(of, askOf(1 - of))),
    ],
    binary: [last, join.seq, join.catch, join.ensuring],
  },
};

/** Lists the programs of each size from 1 up to the limit. */
export const programsUpTo = ({ leaves, unary, binary }, limit) => {
  const bySize = [[], leaves];
  for (let size = 2; size <= limit; size++) {
    const found = bySize[size - 1].flatMap(body => unary.map(f => f(body)));
    for (let left = 1; left < size - 1; left++)
      for (const first of bySize[left])
        for (const second of bySize[size - 1 - left])
          for (const f of binary) found.push(f(first, second));
    bySize.push(found);
  }
  return bySize.flat();
};

/** Makes the same random programs for the same seed. */
export const randomPrograms = ({ leaves, unary, binary }, count, seed) => {
  let state = seed;
  const below = limit => {
    state = (state * 48271) % 2147483647;
    return state % limit;
  };
  const pick = items => items[below(items.length)];
  const make = size => {
    if (size === 1) return pick(leaves);
    if (size === 2 || below(3) === 0) return pick(unary)(make(size - 1));
    const left = 1 + below(size - 2);
    return pick(binary)(make(left), make(size - 1 - left));
  };
  return Array.from({ length: count }, () => make(6 + below(10)));
};

/** Copies a program and gives each node its own number. */
export const numbered = program => {
  let next = 0;
  const visit = node =>
    typeof node === "object"
      ? Object.fromEntries(
          Object.entries({ ...node, id: ++next }).map(([key, value]) => [
            key,
            key === "id" ? value : visit(value),
          ]),
        )
      : node;
  return visit(program);
};

/** A handler and a scope around the program, so that nothing is left open. */
export const closed = body => ({
  type: "scoped",
  body: { type: "handle", clause: { type: "io" }, body },
});
