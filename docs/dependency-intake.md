# Dependency intake

## typescript 6.0.3

- Why: the type tests in `sketch/do/types.ts` need a compiler.
- Alternatives considered: a compiler supplied by hand, which a fresh clone
  would lack.
- Footprint: one dev-only package that depends on nothing else.
- License: Apache-2.0.
- Pinning: exact, in `package.json` and `bun.lock`. Hodos and Heald use the
  same version.

## Skills v6.1.0

- Why: agents that tarlatan launches read only the project's own skills.
- Source: github.com/Ethan826/skills, commit `9917148`, MIT. On 2026-12-27
  each copied file was compared with the tag.
- Selection: the skills the baseline block refers to, and those for Lean,
  gates and functional TypeScript. `effect-v4` is out because Cringle does
  not use Effect. `decision-core-architecture` waits for a design.
- Next: v7.0.0 is in preparation. It moves the baseline block to v6, which
  needs the new `retrospective` skill, so take both together.

## tinyeffect 0.3.4

A test subject in `research/tinyeffect` with its own lockfile. It is MIT and
no other folder imports it.
