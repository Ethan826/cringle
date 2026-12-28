// Prints how many of one block can be stacked in this process.
// Usage: bun tools/timings/depth.mjs ROOT BLOCK, or the same with node
import { resolve } from "node:path";
import { load, wrappers } from "./cases.mjs";
import { deepest, heldBy } from "./checks.mjs";

const [, , root, block] = process.argv;
const lib = await load(resolve(root));
const around = wrappers(lib)[block];
const holds = count => {
  let program = lib.succeed(1);
  for (let i = 0; i < count; i++) program = around(program);
  return heldBy(() => lib.run(program));
};
console.log(deepest(holds));
