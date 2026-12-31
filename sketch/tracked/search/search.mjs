// Runs programs on the library with an abort during each host step in turn and
// without one. Compares each run with the oracle and checks its invariants.
import { actual, logOf, modes } from "./actual.mjs";
import { problemsIn } from "./invariants.mjs";
import { expected } from "./oracle.mjs";
import {
  closed,
  grammars,
  numbered,
  programsUpTo,
  randomPrograms,
} from "./programs.mjs";

// A fourth argument such as 0/4 runs one part of four, so that parts can run
// side by side. All four together run every program.
const [, , name = "wide", limitText = "4", shownText = "5", part = "0/1"] =
  process.argv;
const [index, parts] = part.split("/").map(Number);
const limit = Number(limitText);
const shown = Number(shownText);
const seed = 20261227;
const programsFor = {
  wide: () => programsUpTo(grammars.wide, limit),
  deep: () => programsUpTo(grammars.deep, limit),
  closing: () => programsUpTo(grammars.closing, limit),
  random: () => randomPrograms(grammars.wide, limit, seed),
  tags: () => programsUpTo(grammars.tags, limit),
  operations: () => programsUpTo(grammars.operations, limit),
  randomtags: () => randomPrograms(grammars.tags, limit, seed),
};
const show = node => {
  if (typeof node !== "object") return String(node);
  const { type, id, ...rest } = node;
  const parts = Object.values(rest).map(show);
  return parts.length ? `${type}${id}(${parts.join(", ")})` : `${type}${id}`;
};

const seen = {};
const count = key => {
  seen[key] = (seen[key] ?? 0) + 1;
};
// A search that never reaches an exit says nothing about it.
const exits = ["Done", "Failure", "Defect", "Cancelled"];
const failures = [];
const same = (left, right) => JSON.stringify(left) === JSON.stringify(right);
let programs = 0;
let runs = 0;
const compare = async (program, abortAt, mode) => {
  const want = expected(program, abortAt, mode === "rejecting");
  const { abortedAt, ...run } = await actual(program, abortAt, mode);
  const { primary, errors, steps } = run;
  const got = { log: logOf(run.events), primary, errors, steps };
  const problems = problemsIn({ ...run, abortedAt });
  runs += 1;
  count(want.primary.split(" ")[0]);
  if (want.errors.length) count("with cleanup errors");
  if (abortAt) count(mode);
  if (problems.length || !same(got, want))
    failures.push({ program, abortAt, mode, want, got, problems });
};
const mine = programsFor[name]().filter((_, n) => n % parts === index);
for (const body of mine) {
  const program = numbered(closed(body));
  programs += 1;
  const { steps } = expected(program, 0);
  for (const mode of modes)
    for (let abortAt = 0; abortAt <= steps; abortAt++)
      if (abortAt > 0 || mode === "sync" || mode === "promise")
        await compare(program, abortAt, mode);
}
const bounds = name.startsWith("random")
  ? `, seed ${seed}`
  : ` up to size ${limit}`;
const share = parts > 1 ? `, part ${part}` : "";
console.log(`${name}: ${programs} programs${bounds}${share}, ${runs} runs`);
console.log("reached:", JSON.stringify(seen));
console.log(`${failures.length} disagreements or broken invariants`);

// One smallest example for each way of disagreeing.
const plain = value => JSON.stringify(value).replace(/\d+/g, "");
const groups = Map.groupBy(failures, ({ want, got, abortAt, problems }) =>
  [
    abortAt ? "aborted" : "no abort",
    `${plain(want.primary)} became ${plain(got.primary)}`,
    want.log.join() === got.log.join() ? "same order" : "other order",
    want.errors.length === got.errors.length ? "" : "errors differ",
    problems.length ? `invariant: ${plain(problems[0])}` : "",
  ].join(", "),
);
for (const [group, [first, ...rest]] of [...groups].slice(0, shown)) {
  const { program, abortAt, mode, want, got, problems } = first;
  console.log(
    `\n${group} (${rest.length + 1})\n  ${show(program)}`
      + `\n  abort at ${abortAt}, ${mode}, ${problems.join("; ")}`
      + `\n  rules:   ${JSON.stringify(want)}\n  library: ${JSON.stringify(got)}`,
  );
}
const missed = [...exits, ...modes].filter(key => !seen[key]);
if (missed.length) console.log("never expected:", missed.join());
process.exitCode = failures.length || missed.length || !runs ? 1 : 0;
