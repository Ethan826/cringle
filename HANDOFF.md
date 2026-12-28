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

- [sketch/tracked](sketch/tracked/README.md) is the prototype. It follows the rules of
  the design, except for [F35](docs/findings.md).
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

Stage 2 comes first ([decision 44](docs/decisions.md)). Ethan's
[standing permission](docs/backlog.md#delegation) covers the sessions of tasks 2 and 3,
which do not depend on stage 2.

The drafts of tasks 2 and 3 and their spike folders are in `docs/tasks` on Ethan's Mac,
and are not in Git yet. Load the tl-coordinator skill before a session. The wrapper is
`~/.config/tarlatan/tl-cringle`.

Six agents prepared this work outside tarlatan ([decision 45](docs/decisions.md)). Their reports and drafts are in
`~/Desktop/projects/cringle-runs/wave1`. The draft of the formal model is not there yet. It
is in `/private/tmp/claude-501/s/904838804831/scratchpad/wave1/model`, which a restart of the
Mac may delete.

1. **Stage 2, the Lean statements for C1 to C5.** Write definitions and
   statements only, and bring them to Ethan before proving any.
   - Start from the [notes on finalizers](research/finalizers.md). They compare three papers
     with C1a, C1b, C2b and C3, and end with a plan for the model.
   - Use the proof-dossier skill. Label each statement and its status.
   - Take the kinds of program from the
     [search](sketch/tracked/search/README.md). `search/oracle.mjs` is a draft of
     the meaning, but do not trust it: F19 was a mistake in it. Start from the
     rules in the design.
   - Treat an open as one step that also hands over ownership.
   - Each statement has to rule out the cases listed in the design under
     [stage 2](docs/design.md#stage-2-what-to-state-and-prove).
   - [F35 to F37](docs/findings.md) are new. F35 is a defect in the prototype. Fix it with a
     test that fails first, and add `ensuring`, `scoped` and a recovery inside a `finally`
     to the search.
   - A second agent then tries to break the statements. Lean checks a proof against its
     statement, and cannot tell whether the statement says what we mean.
   - C6 and C7 come after. They need the premise that one key type means one
     operation.
2. **`Option` and unions of options.** The draft, `2026-12-28-option-unions.md`,
   needs these changes before its Codex review.
   - Take the types from `types/2026-12-28-option-unions-spike/option2.ts` in
     `cringle-runs/wave1`. They accept a union and keep `flatMap(some)` exact. The agent that
     wrote them tested them, and nobody has checked them since.
   - Take the test table from `attack.md` there. It has 74 ordinary programs that fail
     today. The coordinator ran four of them again.
   - The session may change how the functions read their arguments, so that
     `reduce(O.map, start)` is refused or fails with a clear error. The new types of `Result`
     (`types/lab/S3`) ship only together with that ([decision 49](docs/decisions.md)).
   - Allow the implementer to change `src/result-map.ts` and the tests of `Result`. Ask
     for a comment that explains the limit of decision 38, and for a test that each
     callback gets the same object that the result contains.
3. **The comparison with Lean.** The draft, `2026-12-28-lean-comparison.md`,
   works with its spike. `lean.patch` in
   `cringle-runs/wave1` brings it up to date with `Result`. The coordinator ran it on a fresh
   copy, and all 1,169 cases agreed. `literature.md` there has sources for C2b and C3, which
   nobody has checked.

## Waiting for Ethan

Ethan has no open question here.

[Decision 46](docs/decisions.md) settles F35 to F37. None of it is done yet.

Later steps need Ethan's OK, as the
[delegation](docs/backlog.md#delegation) says: each session close, each commit of a
session's code and each push.

## Effection

Effection has the problem that C1b is about, in its
[issue 1190](https://github.com/thefrontside/effection/issues/1190). Its authors know, and they
recommend `ensure()` in a `scoped()` in place of cleanup in `finally`. We ran that on 4.3.0,
and it works. Their `scoped` already uses our idea inside: it yields once more before it
ends, so that the driver can answer with `return`. That is a source for C1b that nobody has
checked yet.

None of the seven shapes that we tried makes cleanup inside a `finally` safe there. A new
wrapper, `shielded`, does, on a copy of their source at `dc642b3`. That answers a question left
open in [issue 1154](https://github.com/thefrontside/effection/issues/1154).

- The first version changed their `critical()` and broke 18 steps of their own suite. The
  second lost errors, as in F35. The third passes our eight tests.
- With the third version, their suite passed twice. In the run before those, the test "prints
  falsy non-Error causes" failed once. It did not fail again in 20 runs under load, on
  either version. We have no explanation.
- A second `shielded` in one `finally` does not run, as in F36.

The patch, the tests, a search over small programs and the results are in
`~/Desktop/projects/cringle-runs/effection`. [Decision 48](docs/decisions.md) says what we
give its authors. Ethan reads a folder for `issue-repros` and one comment before anything is
posted. Both wait for F35.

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
- The coordinator missed the limit of 250 lines twice while no gate checked it.
  `tools/lines.mjs` now does.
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
