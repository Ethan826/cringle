# Dependency intake

## typescript 6.0.3

- Why: the type tests in `sketch/do/types.ts` need a compiler.
- Alternatives considered: a compiler supplied by hand, which a fresh clone
  would lack.
- Footprint: one dev-only package that depends on nothing else.
- License: Apache-2.0.
- Pinning: exact, in `package.json` and `bun.lock`. Hodos and Heald use the
  same version.

## prettier 3.10.3

- Why: Ethan wants the same formatting as Hodos. `.prettierrc.json` is a copy
  of the one in Hodos.
- Alternatives considered: formatting by hand, which had already drifted.
- Footprint: one dev-only package that depends on nothing else.
- License: MIT.
- Pinning: exact. Hodos uses the same version.

## Skills v7.0.0

- Why: agents that tarlatan launches read only the project's own skills.
- Source: github.com/Ethan826/skills, commit `06ff728`, MIT. On 2026-12-28
  the files were copied from an archive of the tag. `VENDORED.json` has the hash of
  each one, and `bun run skills` compares them.
- Selection: the skills the baseline block refers to, and those for Lean,
  gates and functional TypeScript. `effect-v4` is a source of rules, and
  [code style](code-style.md) says how they apply without Effect. `decision-core-architecture` waits for a design.
- Change from v6.1.0: the baseline block in `AGENTS.md` moved to v6. The new
  block refers to the `retrospective` skill, so that skill is copied too. The skill asks for a
  look back after each piece of work and before each commit, even when the work went
  well. The block asks for it only after a mistake. Here, follow the
  skill. A hook asks for a retrospective before each commit.

## tinyeffect 0.3.4

A test subject in `research/tinyeffect` with its own lockfile. It is MIT and
no other folder imports it.

## Effect 4.2.1 and Hodos 769d0e5

The [port and notices](../sketch/do/THIRD_PARTY_NOTICES.txt) identify
each source and modification. Both projects use the MIT license.
We need Effect's four HKT slots and variance rules. Hodos's two slots
cannot express them all. We adapted its type class instances and law
checks instead. The port adds no packages, install hooks or binaries.
We review upstream changes by hand. Importing Effect would make even
type-only consumers resolve its declarations.

## fast-check 5.0.1

The property tests need generated functions and shrinking. The standard
library and TypeScript supply neither. A hand-written list of examples
is still useful for checking which failure wins. Hodos already uses
fast-check, so we chose the same version over adding a different test
framework. Nicolas Dubien maintains fast-check and its only dependency,
pure-rand. Both use the MIT license and neither runs install scripts.
Both are development tools. Only the law tests import fast-check.
Bun pins fast-check exactly and locks pure-rand to 8.4.2. Review
[upstream releases](https://github.com/dubzzz/fast-check/releases) before
upgrading, particularly changes to async checks and counterexample replay.
