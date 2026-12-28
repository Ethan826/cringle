# Cringle handoff, 2026-12-27

Read the approved [plan](docs/plan.md) first, then the
[findings](docs/findings.md). The plan says which stage we are in. The
[design](docs/design.md) awaits approval, and
[sketch/tracked](sketch/tracked/README.md) is its prototype.

Current starting point. Read the [vision](VISION.md), which Ethan updated on
2026-12-27. Its three price handlers now work in TypeScript, and `finally`
runs across nested handlers. See [the sketch](sketch/do/README.md). The
[async experiment](research/async.md) tests cooperative cancellation
and release order with explicit scopes and `ensuring`. The next review
covers [outcome and recovery laws](research/laws/outcomes.md). The outer
catch prototype ran in a temporary copy. The [catalog](docs/guarantees.md)
shows which claims have Lean proofs. Async proofs have not started.

The folder became a Git repository on the evening of 2026-12-27, with vendored
skills and `bun run verify`. Commands are in [AGENTS.md](AGENTS.md), decisions
in [docs/decisions.md](docs/decisions.md) and open work, with the advice on
tarlatan, in [docs/backlog.md](docs/backlog.md).

Update after the first comparison. Ethan clarified that the starting point
is fp-ts with Effect-style HKTs and generator-based do. Use Lean for useful
proofs. See the updated [vision](VISION.md), [tinyeffect results](research/tinyeffect/README.md)
and [first proofs](research/laws/Do.lean). The original handoff below
predates those results and the permission to run the comparison.

## Original handoff

For the next person or agent who works on Cringle. Read [VISION.md](VISION.md)
first. This page says how the idea came up, what is known, and what comes next.

## State

- The folder has the vision, this page and [one sketch](sketch/effects.ts). It has
  no Git repository, no package and no tests. Nothing is public.
- The name `cringle` was free on npm on 2026-12-27. Nobody has reserved it.
- The owner, Ethan, chose the name and asked for the folder and the vision. Ethan
  has not said yet whether the text of the vision is right.

## What the owner said

The idea came up during work on Hodos, a library for paths, which has its own small
`Option`, `Result`, `pipe` and encoding of higher-kinded types. In short:

1. fp-ts is no longer developed, and Effect brings a runtime with fibers. Is there
   room for a small library of these data types, without the most exotic parts?
2. true-myth has no IO.
3. The library should have something like algebraic effects. Look at Waxwing and
   Koka.
4. fp-ts has no notation with generators.

## What was checked on 2026-12-27

- The development of Effect 4 has moved from the repository `effect-smol` to
  `Effect-TS/effect`. The last version of fp-ts is 2.16.11, of August 2025, and its
  README calls Effect its successor.
- `Option` and `Result` of effect 4.2.1 can be used without its runtime. A small
  program with them had 14.5 kB, or 5.3 kB after gzip. The same program with the
  code of Hodos had 0.2 kB after gzip.
- The sketch compiles with strict types and runs on Node 26.6.0. The vision has its
  limits: how deep programs can nest, how fast it is, and what it leaves out.
- tinyeffect 0.3.4, from March 2025, is very close to the idea. This comes from its
  README. Nobody has run it for this comparison.

## What is not known

- Whether tinyeffect does the job. A script to test it was written, and the
  permission check of Claude Code refused to run it. Do not work around that. Ask
  Ethan, who can allow it.
- Whether algebraic-effects-ts, effkit and algebraify are useful. Only their
  descriptions were read, and for effkit and algebraify parts of the README.
- Whether true-myth starts the work of a `Task` as soon as a program makes one. This
  was said to Ethan as a fact and was never tested.

## Next steps

1. Ask Ethan to read the vision and to correct it.
2. Compare tinyeffect with the vision, after Ethan has allowed the test:
   - Does `finally` in a program run when a handler stops it?
   - If one of two parallel programs fails, does the other one stop and clean up?
   - How deep can programs nest, and how long do 1,000,000 operations take?
   - What happens if a handler continues a program twice?
   - Which mistakes does the compiler find, and how clear are its messages?
3. Show Ethan the result with a recommendation: use tinyeffect, improve it, or build
   Cringle.
4. Only if Cringle has a reason of its own, write a design. Begin with async
   operations and cleanup, because they decide whether the library can stay small.

## How Ethan likes to work

- Ethan reads the code of a library before its tests, and prefers a readable
  functional style with names from Effect.
- Find what others have published before you invent something, and say where each
  part comes from.
- Ethan questions claims without evidence. Run a test before you make the claim.
- Ask before you push, publish, or add a dependency.
- Use American spelling and no emoji. Keep messages short.

## Where to look

- Hodos, in `~/Desktop/projects/hodos`: `src/domain/option.ts`, `result.ts`,
  `flow.ts` and `type-lambda.ts`, and the tests that compare them with Effect.
- Waxwing, in `~/Desktop/waxwing`: `research/effect-kinds/decision-memo.md` asks
  what an effect type can promise.
