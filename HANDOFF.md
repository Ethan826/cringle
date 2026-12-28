# Cringle checkpoint, 2026-12-28

Read this page first, then the [plan](docs/plan.md) and the
[design](docs/design.md). If this page disagrees with `git log` or the files,
they are right.

## Where we are

`Option` and `Result` are done, and no tarlatan session is open. Start with
[Next](#next-in-this-order).

Stage 1 is over, and the [design](docs/design.md) and the
[evidence standard](docs/evidence.md) are approved. Nobody has started
the Lean statements of stage 2.

- [sketch/tracked](sketch/tracked/README.md) is the prototype. It follows all
  eleven rules of the design.
- [src/option.ts](src/option.ts) is the first library file. It has eight functions
  and neither `yield*` nor instances. Its [task](docs/tasks/2026-12-28-option.md)
  has the record of the session.
- `Result` has nine functions, in [src/result.ts](src/result.ts) and two files beside
  it. Its [task](docs/tasks/2026-12-28-result.md) has the record of the session.
- The first sketch, `sketch/do`, is older. The prototype still imports `Option`,
  `Result`, `pipe` and the type classes from it.
- The 44 Lean theorems in `research/laws` describe an older model. They do not
  support the design. [Evidence](docs/evidence.md) says why, claim by claim.
- No claim has a proof for the current design. C1 to C5 are the core.

## Next, in this order

Ethan's [standing permission](docs/backlog.md#delegation) covers the sessions of
tasks 1 and 2. Task 3 does not depend on them.

The drafts of tasks 1 and 2 and their spike folders are in `docs/tasks` on Ethan's
Mac, and are not in Git yet. Load the tl-coordinator skill before a session. The
wrapper is `~/.config/tarlatan/tl-cringle`.

1. **`Option` and unions of options.** The draft, `2026-12-28-option-unions.md`,
   needs these changes before its Codex review.
   - On `main`, a step saved from `flatMap(some)` keeps its exact type when it is called
     later. With the draft's types, it does not. Look for types that keep it exact and
     also accept a union of options. If there are none, Ethan decides.
   - Split `test/option.test.mjs` (337 lines) and `tools/gates.test.mjs` (524 lines),
     and add a gate for the limit of 250 lines. Ethan approved
     this in [decision 41](docs/decisions.md).
   - Allow the implementer to change `src/result-map.ts` and the tests of `Result`. Ask
     for a comment that explains the limit of decision 38, and for a test that each
     callback gets the same object that the result contains.
2. **The comparison with Lean.** The draft, `2026-12-28-lean-comparison.md`,
   works with its spike. `Result` is now three files and the draft lists
   one, so add the other two.
3. **Stage 2, the Lean statements for C1 to C5.** Write definitions and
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

## Waiting for Ethan

Two questions about the [evidence page](docs/evidence.md#what-the-design-borrows) are open.

1. Should C2 move from rule 5 to rule 4? Recommended.
2. Should the statements of stage 2 also rule out the bad outcomes that we saw in other
   libraries? Recommended.

Later steps need Ethan's OK, as the
[delegation](docs/backlog.md#delegation) says: each session close, each commit of a
session's code and each push.

## Waiting for others

- The Skills session has our proposed rule about constructors and predicates for
  tagged values in its backlog. Until that session accepts or rejects it, the rule stays in
  [code style](docs/code-style.md).

## How to check the work

`bun run verify` takes a few minutes. It is faster to run its parts side by side:
`bun run types`, `bun run witnesses`, `bun run search`, the three parts of
`bun run search:full`, and `bun run proofs --compare`. Run `bun run gates` alone,
since each of its tests has a limit of 5 seconds. Other projects run proofs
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
- `Result` passed every test and agreed with
  Lean while TypeScript refused ordinary programs. For a type, try code that a user
  would write without annotations.
- No gate checks the limit of 250 lines, and the coordinator missed it twice.
- An agent opened the retrospective skill, did not do what it says, and made three
  commits without a retrospective. It treated the prose review the same way and ran
  only the linter. When you open a skill, write down what it asks for before a commit
  or a push, and do those steps.
- [A hook](tools/retro-hook.py) now stops `git commit` in Claude Code until there is a
  retrospective. The Claude agents that tarlatan starts load it too. Codex does not.
- `~/Desktop/projects/cringle-runs/kit` has the trial tools: the planted defects, the
  type cases and the Lean comparison. Its `README.txt` explains them.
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
