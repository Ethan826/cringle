// What makes a measurement worth reporting: the work gave the right answer,
// and a stack of blocks ended because the call stack ran out and for no other
// reason. tools/gates-timings.test.mjs holds the cases.
const start = 250;
const limit = 32_000;
const precision = 100;

/** Refuses a case that did not do its work, even if both versions fail it. */
export const checkAnswer = (name, expected, answer) => {
  if (answer !== expected)
    throw Error(`${name}: the answer is ${answer}, expected ${expected}`);
};

/** Whether a run is done. Any problem but a full call stack is thrown. */
export const heldBy = work => {
  const problems = [];
  try {
    const exit = work();
    if (exit._tag === "Done") return true;
    problems.push(exit.error, ...(exit.errors ?? []));
  } catch (error) {
    problems.push(error);
  }
  const isFull = problems.some(problem => problem instanceof RangeError);
  if (!isFull) throw problems.find(Boolean) ?? Error("the run did not end");
  return false;
};

/**
 * The most blocks that hold, to within 100 in one process. The limit can move
 * while the engine compiles the code, so another process may find another.
 * One run of a deep stack can take seconds, because its time grows with the
 * square of the depth. So the search starts small and doubles.
 */
export const deepest = holds => {
  if (!holds(1)) throw Error("one block alone does not work");
  let high = start;
  while (high < limit && holds(high)) high *= 2;
  if (high >= limit && holds(limit))
    throw Error(`${limit} blocks still work, so the limit is unknown`);
  let low = high === start ? 1 : high / 2;
  while (high - low > precision) {
    const middle = (low + high) >> 1;
    if (holds(middle)) low = middle;
    else high = middle;
  }
  return low;
};
