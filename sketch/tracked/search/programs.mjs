// Every program up to a size, as plain data. Each node counts as one, and so
// does a release. The bounds and what they leave out are in README.md.

const leaf = type => ({ type });
const acquire = how => ({ type: "acquire", how });
const clauses = {
  works: leaf("io"),
  throws: leaf("throw"),
  stops: leaf("stop"),
  opens: acquire("works"),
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

/** Wide has every kind of node. Deep has few, so it reaches larger programs. */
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
      ...Object.values(clauses).map(wrap.handle),
    ],
    binary: Object.values(join),
  },
  deep: {
    leaves: [...["ret", "io", "stop", "ask"].map(leaf), acquire("works")],
    unary: [wrap.scoped, wrap.handle(clauses.stops)],
    binary: [join.seq, join.recover, join.ensuring],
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
