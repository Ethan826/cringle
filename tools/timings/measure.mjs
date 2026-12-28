// Measures the times of one version in a process of its own, so that neither
// version runs on code that the engine compiled for the other. Prints JSON.
// Usage: bun tools/timings/measure.mjs ROOT, or the same with node
import { resolve } from "node:path";
import { casesOf, load } from "./cases.mjs";
import { checkAnswer } from "./checks.mjs";

const warmups = 3;
const samples = 5;
const nanoseconds = 1000;

/** CPU time, which includes the engine's own threads, for one operation. */
const timeOnce = ({ work, per }) => {
  const start = process.cpuUsage();
  const answer = work();
  const { user, system } = process.cpuUsage(start);
  return { answer, time: ((user + system) * nanoseconds) / per };
};
const measure = (name, each) => {
  for (let i = 0; i < warmups; i++) each.work();
  const all = Array.from({ length: samples }, () => timeOnce(each));
  for (const { answer } of all) checkAnswer(name, each.expected, answer);
  const sorted = all.toSorted((a, b) => a.time - b.time);
  return sorted[samples >> 1];
};

const cases = casesOf(await load(resolve(process.argv[2])));
const times = Object.entries(cases).map(([name, each]) => [
  name,
  measure(name, each),
]);
console.log(JSON.stringify(Object.fromEntries(times)));
