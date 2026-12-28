// Compares the library with the oracle on every program up to a size, with an
// abort during each host step in turn and without one.
import { actual } from "./actual.mjs";
import { expected } from "./oracle.mjs";
import { closed, grammars, numbered, programsUpTo } from "./programs.mjs";

const [, , name = "wide", limitText = "4", shownText = "5"] = process.argv;
const limit = Number(limitText);
const shown = Number(shownText);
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
let programs = 0;
let runs = 0;
for (const body of programsUpTo(grammars[name], limit)) {
  const program = numbered(closed(body));
  programs += 1;
  const { steps } = expected(program, 0);
  // An abort can add steps in a recovery that would not have run, so go on
  // until the abort comes too late.
  for (let abortAt = 0; abortAt <= steps; abortAt++) {
    const want = expected(program, abortAt);
    count(want.primary.split(" ")[0]);
    if (want.errors.length) count("with cleanup errors");
    if (abortAt) count("aborted");
    for (const isAsync of [false, true]) {
      runs += 1;
      const got = await actual(program, abortAt, isAsync);
      if (JSON.stringify(got) !== JSON.stringify(want))
        failures.push({ program, abortAt, isAsync, want, got });
    }
  }
}
console.log(
  `${name}: ${programs} programs of size 1 to ${limit}, ${runs} runs`,
);
console.log("exits expected:", JSON.stringify(seen));
console.log(`${failures.length} disagreements`);
// One smallest example for each way of disagreeing.
const plain = value => JSON.stringify(value).replace(/\d+/g, "");
const groups = Map.groupBy(failures, ({ want, got, abortAt }) =>
  [
    abortAt ? "aborted" : "no abort",
    `${plain(want.primary)} became ${plain(got.primary)}`,
    want.log.join() === got.log.join() ? "same order" : "other order",
    want.errors.length === got.errors.length ? "" : "errors differ",
  ].join(", "),
);
for (const [group, [first, ...rest]] of [...groups].slice(0, shown)) {
  const { program, abortAt, isAsync, want, got } = first;
  console.log(
    `\n${group} (${rest.length + 1})\n  ${show(program)}`
      + `\n  abort at ${abortAt}, ${isAsync ? "async" : "sync"}`
      + `\n  rules:   ${JSON.stringify(want)}\n  library: ${JSON.stringify(got)}`,
  );
}
const missed = exits.filter(exit => name === "wide" && !seen[exit]);
if (missed.length) console.log("never expected:", missed.join());
process.exitCode = failures.length || missed.length || !runs ? 1 : 0;
