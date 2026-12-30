# Timings of the prototype

Measured on GitHub runners on 2026-12-28 by [tools/timings](../tools/timings/compare.mjs), with ten
rounds for each runtime. Times are CPU nanoseconds for one operation, as medians. A case is slower
or faster only if all ten rounds agree. Runners differ in speed, so compare numbers only within
one table.

The loop cases make two small checks on each of 25,000 short strings.

## The same code twice

Both sides are `fb53cc4`. The differences show the noise.

### Node

| Case | Before | After | Ratio | Verdict |
| --- | --- | --- | --- | --- |
| loop: flatMap | 10.9 | 10.4 | 0.92 | no difference shown |
| loop: Result.gen, new block for each name | 1153.1 | 1077.0 | 0.95 | no difference shown |
| loop: Program.gen, new block for each name | 2082.7 | 2200.9 | 1.01 | no difference shown |
| loop: fn, defined once | 1298.4 | 1302.1 | 1.00 | no difference shown |
| loop: one Program.gen around it, fn inside | 62.0 | 61.2 | 0.98 | no difference shown |
| block: none | 2048.9 | 2100.3 | 0.96 | no difference shown |
| block: ensuring, nothing to do | 3785.8 | 3960.2 | 1.06 | no difference shown |
| block: scoped, nothing to do | 5963.1 | 6038.2 | 1.00 | no difference shown |
| block: catchTag, nothing to do | 1951.0 | 1757.6 | 0.96 | no difference shown |
| block: handle, nothing to do | 2023.5 | 1412.5 | 0.87 | no difference shown |
| block: catchTag that recovers | 1876.0 | 1849.1 | 0.96 | no difference shown |
| block: handle, asked once | 2711.6 | 2741.2 | 1.01 | no difference shown |
| pipe: one step | 5.4 | 5.4 | 1.00 | no difference shown |
| pipe: three steps | 5.4 | 5.4 | 1.00 | no difference shown |
| pipe: three nested calls | 5.4 | 5.4 | 1.00 | no difference shown |

Blocks that can be stacked, lowest to highest of five runs:

| Block | Before | After |
| --- | --- | --- |
| ensuring | 1687 to 1937 | 1687 to 1750 |
| scoped | 1250 to 1437 | 1312 to 1312 |
| catchTag | 1375 to 1375 | 1375 to 1375 |
| handle | 1625 to 1625 | 1625 to 1625 |

### Bun

| Case | Before | After | Ratio | Verdict |
| --- | --- | --- | --- | --- |
| loop: flatMap | 55.7 | 58.4 | 1.06 | no difference shown |
| loop: Result.gen, new block for each name | 220.8 | 217.4 | 0.96 | no difference shown |
| loop: Program.gen, new block for each name | 598.6 | 586.9 | 0.98 | no difference shown |
| loop: fn, defined once | 456.1 | 458.8 | 1.01 | no difference shown |
| loop: one Program.gen around it, fn inside | 86.9 | 85.7 | 0.99 | no difference shown |
| block: none | 410.1 | 411.2 | 1.00 | no difference shown |
| block: ensuring, nothing to do | 1621.8 | 1625.3 | 0.91 | no difference shown |
| block: scoped, nothing to do | 1441.2 | 1226.3 | 0.93 | no difference shown |
| block: catchTag, nothing to do | 1002.0 | 1089.9 | 1.13 | no difference shown |
| block: handle, nothing to do | 528.3 | 505.7 | 0.98 | no difference shown |
| block: catchTag that recovers | 1658.2 | 2086.5 | 1.16 | no difference shown |
| block: handle, asked once | 1090.8 | 1101.0 | 1.00 | no difference shown |
| pipe: one step | 0.4 | 0.4 | 1.00 | no difference shown |
| pipe: three steps | 2.6 | 2.6 | 1.00 | no difference shown |
| pipe: three nested calls | 3.6 | 3.7 | 1.01 | no difference shown |

Blocks that can be stacked, lowest to highest of five runs:

| Block | Before | After |
| --- | --- | --- |
| ensuring | 4937 to 4937 | 4937 to 4937 |
| scoped | 3812 to 3812 | 3812 to 3812 |
| catchTag | 4625 to 4750 | 4625 to 4750 |
| handle | 5187 to 5437 | 5437 to 5437 |

## `48b9571` against `fb53cc4`

Between these versions, `ensuring`, handlers and recovery changed how they close a program.

### Node

| Case | Before | After | Ratio | Verdict |
| --- | --- | --- | --- | --- |
| loop: flatMap | 15.8 | 24.0 | 1.19 | no difference shown |
| loop: Result.gen, new block for each name | 1145.3 | 1130.7 | 0.97 | no difference shown |
| loop: Program.gen, new block for each name | 2282.4 | 2386.3 | 1.08 | no difference shown |
| loop: fn, defined once | 1230.3 | 1302.8 | 1.05 | no difference shown |
| loop: one Program.gen around it, fn inside | 76.7 | 79.9 | 1.01 | no difference shown |
| block: none | 1360.1 | 1401.9 | 1.18 | no difference shown |
| block: ensuring, nothing to do | 3030.6 | 3835.0 | 1.29 | no difference shown |
| block: scoped, nothing to do | 4262.9 | 4442.6 | 1.09 | no difference shown |
| block: catchTag, nothing to do | 1715.8 | 2068.5 | 1.32 | no difference shown |
| block: handle, nothing to do | 1414.0 | 1547.0 | 1.45 | no difference shown |
| block: catchTag that recovers | 1893.5 | 1878.3 | 0.98 | no difference shown |
| block: handle, asked once | 2861.4 | 2693.6 | 0.95 | no difference shown |
| pipe: one step | 5.2 | 5.2 | 1.00 | no difference shown |
| pipe: three steps | 5.2 | 5.2 | 1.00 | no difference shown |
| pipe: three nested calls | 5.2 | 5.2 | 1.00 | no difference shown |

Blocks that can be stacked, lowest to highest of five runs:

| Block | Before | After |
| --- | --- | --- |
| ensuring | 4000 to 4000 | 1687 to 1937 |
| scoped | 1312 to 1312 | 1250 to 1312 |
| catchTag | 1375 to 1375 | 1375 to 1375 |
| handle | 1625 to 1625 | 1625 to 1625 |

### Bun

| Case | Before | After | Ratio | Verdict |
| --- | --- | --- | --- | --- |
| loop: flatMap | 50.0 | 47.8 | 0.81 | no difference shown |
| loop: Result.gen, new block for each name | 186.8 | 184.8 | 1.00 | no difference shown |
| loop: Program.gen, new block for each name | 481.7 | 556.3 | 1.18 | no difference shown |
| loop: fn, defined once | 348.7 | 425.2 | 1.20 | slower |
| loop: one Program.gen around it, fn inside | 74.9 | 74.3 | 0.99 | no difference shown |
| block: none | 300.7 | 356.5 | 1.18 | slower |
| block: ensuring, nothing to do | 1030.6 | 1214.5 | 1.10 | no difference shown |
| block: scoped, nothing to do | 1169.0 | 1243.3 | 1.11 | no difference shown |
| block: catchTag, nothing to do | 926.3 | 1040.1 | 1.15 | no difference shown |
| block: handle, nothing to do | 400.8 | 499.9 | 1.27 | slower |
| block: catchTag that recovers | 1214.8 | 1753.1 | 1.49 | no difference shown |
| block: handle, asked once | 1687.1 | 1177.2 | 0.68 | faster |
| pipe: one step | 0.4 | 0.4 | 1.02 | no difference shown |
| pipe: three steps | 2.3 | 2.3 | 1.00 | no difference shown |
| pipe: three nested calls | 3.0 | 3.0 | 1.00 | no difference shown |

Blocks that can be stacked, lowest to highest of five runs:

| Block | Before | After |
| --- | --- | --- |
| ensuring | 9937 to 11812 | 4937 to 4937 |
| scoped | 3750 to 3750 | 3812 to 3812 |
| catchTag | 5000 to 5187 | 4625 to 4750 |
| handle | 5437 to 5437 | 5125 to 5437 |

## A planted slowdown

On 2026-12-29 we compared `f7030f1` with the same code and a loop that wastes time, in ten rounds on
GitHub. The loop ran once for each `ensuring`, `scoped` and `handle`, and twice as long for each
`catchTag`. Measured alone on the Mac, the short loop took about 0.7
microseconds on Node and 0.5 on Bun. The other cases did not change, and none of them got a
verdict.

| Case | Node | Verdict | Bun | Verdict |
| --- | --- | --- | --- | --- |
| ensuring, nothing to do | 1.15 | no difference shown | 1.04 | no difference shown |
| scoped, nothing to do | 1.04 | no difference shown | 1.23 | slower |
| catchTag, nothing to do | 1.31 | no difference shown | 1.14 | no difference shown |
| handle, nothing to do | 1.17 | no difference shown | 1.64 | slower |
| catchTag that recovers | 1.34 | slower | 0.91 | no difference shown |
| handle, asked once | 1.11 | slower | 1.29 | slower |

The timings reported five of the twelve slowdowns. They missed one of 1.31 times, and in one
case the median says that the slower code was faster. So "no difference shown" does not rule out a
slowdown of a third.

