// Decides whether one version is slower than another. A round holds the
// time and the answer of every case, for the version before and the version
// after. tools/gates-timings.test.mjs holds the cases.
//
// The ratio says how large the difference is; the verdict does not say whether
// it matters.
const fewestRounds = 6;

const median = numbers => {
  const sorted = numbers.toSorted((a, b) => a - b);
  const middle = sorted.length >> 1;
  return sorted.length % 2
    ? sorted[middle]
    : (sorted[middle - 1] + sorted[middle]) / 2;
};
const verdictOf = ratios => {
  if (ratios.every(ratio => ratio > 1)) return "slower";
  if (ratios.every(ratio => ratio < 1)) return "faster";
  return "no difference shown";
};

const checkNames = (names, rounds) => {
  if (names.length === 0) throw Error("no case was measured");
  const wanted = names.toSorted().join();
  const sides = rounds.flatMap(({ before, after }) => [before, after]);
  if (sides.some(side => Object.keys(side).sort().join() !== wanted))
    throw Error("the versions measured different cases");
};
const compareCase = rounds => name => {
  const pairs = rounds.map(({ before, after }) => [before[name], after[name]]);
  const odd = pairs.find(([before, after]) => before.answer !== after.answer);
  if (odd) {
    const [before, after] = odd.map(({ answer }) => answer);
    throw Error(`${name}: the answers differ, ${before} and ${after}`);
  }
  const ratios = pairs.map(([before, after]) => after.time / before.time);
  return {
    name,
    before: median(pairs.map(([before]) => before.time)),
    after: median(pairs.map(([, after]) => after.time)),
    ratio: median(ratios),
    verdict: verdictOf(ratios),
  };
};

/** One row for each case. Versions that did different work are refused. */
export const compareRounds = rounds => {
  if (rounds.length < fewestRounds)
    throw Error(
      `${rounds.length} rounds, and a verdict needs at least ${fewestRounds}`,
    );
  const names = Object.keys(rounds[0].before);
  checkNames(names, rounds);
  return names.map(compareCase(rounds));
};

/**
 * How likely it is that a table of equal versions has a verdict anyway. It
 * takes every round and every case as a fair and separate coin.
 */
export const chanceOfFalseVerdict = (rounds, cases) =>
  1 - (1 - 2 / 2 ** rounds) ** cases;

/** The order of the two versions in a round. They take turns. */
export const orderOf = round =>
  round % 2 === 0 ? ["before", "after"] : ["after", "before"];
