# Cringle checkpoint, 2026-12-28

Read this page first, then the [plan](docs/plan.md) and the
[design](docs/design.md). If this page disagrees with `git log` or the files,
they are right.

## Where we are

Stage 1 is over. On 2026-12-28 Ethan approved the fifth draft of the design with
string keys, the [evidence standard](docs/evidence.md), the start of stage 2 and
the setup of tarlatan. See decisions 24 and 25 in
[docs/decisions.md](docs/decisions.md). The Lean statements of
stage 2 have not begun.

- [sketch/tracked](sketch/tracked/README.md) is the prototype. It follows all
  eleven rules of the design.
- [src/option.ts](src/option.ts) is the first library file. It has eight functions
  and neither `yield*` nor instances. Its [task](docs/tasks/2026-12-28-option.md)
  has the record of the session.
- The first sketch, `sketch/do`, is older. The prototype still imports `Option`,
  `Result`, `pipe` and the type classes from it.
- The 44 Lean theorems in `research/laws` describe an older model. They do not
  support the design. [Evidence](docs/evidence.md) says why, claim by claim.
- No claim has a proof for the current design. C1 to C5 are the core.

## Next, in this order

Tasks 1 and 2 do not depend on each other.

1. **Stage 2, the Lean statements for C1 to C5.** Write definitions and
   statements only, and bring them to Ethan before proving any.
   - Use the proof-dossier skill. Label each statement and its status.
   - Take the kinds of program from the
     [search](sketch/tracked/search/README.md). `search/oracle.mjs` is a draft of
     the meaning, but do not trust it: F19 was a mistake in it. Start from the
     rules in the design.
   - Treat an open as one step that also hands over ownership.
   - Each statement has to rule out the cases listed in the design under
     [stage 2](docs/design.md#stage-2-what-to-state-and-prove).
   - A second agent then tries to break the statements. AGENTS.md says which
     model does formal work.
   - C6 and C7 come after. They need the premise that one key type means one
     operation.
2. **Tarlatan, for `Result` without `gen`.** The
   [task](docs/tasks/2026-12-28-result.md) is approved. The
   [backlog](docs/backlog.md#gaps-in-the-gates-and-tests) has five gaps to close,
   one of them before `src` gets a second file. The
   [delegation](docs/backlog.md#delegation) says what needs Ethan's OK.

## Waiting for Ethan

Nothing is open. Each push still needs its own OK.

## Waiting for others

- The Skills session has a proposed rule about constructors and predicates for
  tagged values. It has not answered. When skills v7.0.0 is out, update the
  copies and the agent baseline to v6 together with the `retrospective` skill.

## How to check the work

`bun run verify` takes a few minutes. It is faster to run its parts side by side:
`bun run types`, `bun run witnesses`, `bun run search`, the three parts of
`bun run search:full`, and `bun run proofs --compare`. Other projects run proofs
on this Mac, so a slow Lean check is usually load. Look at `uptime` before you
suspect a hang.

## What we learned

- Four reviews and three searches each found defects that all earlier tests had
  passed. Reproduce a finding, see its test fail, and then fix it.
- Agreement between the library and the oracle is not enough. One author wrote
  both. Keep the [invariants](sketch/tracked/search/invariants.mjs) free of both.
- Before you trust a planted defect, run the unchanged code as a control. Once,
  every defect looked caught because the suite was already failing.
- Point a new search at an older commit. It should find the defects we know.
- After Prettier runs, check that each `@ts-expect-error` is still beside its
  target. The compiler reports one that is not.
- `pipe` in the sketch takes three steps. In `.mjs` files a fourth is dropped
  without an error (F9).
- In this shell, `grep` skips ignored files and zsh rejects a pattern that matches
  nothing. Before you say that something is absent, search for something you know
  is there.

## How Ethan works on this

- Ethan sends reviews from an outside reviewer as pasted text, with an archive in
  `/private/tmp`. They ask for fixes, and they are not approvals.
- Ethan reads designs closely and wants established functional programming names,
  constructors for tagged values, and claims with evidence.
- Ask for decisions as a short numbered list with a recommendation for each.
