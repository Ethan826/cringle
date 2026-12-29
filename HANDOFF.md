# Cringle checkpoint, 2026-12-28

Read this page first, then the [plan](docs/plan.md) and the
[design](docs/design.md). If this page disagrees with `git log` or the files,
they are right.

## Where we are

**Start with [Resume here](#resume-here).** `Option` and `Result` are done, and no tarlatan
session is open. The [design](docs/design.md) and the [evidence standard](docs/evidence.md) are
approved. The Lean model of the design has ten claims, C0 to C5. Two of them are proved.

- [sketch/tracked](sketch/tracked/README.md) is the prototype. It follows the rules of
  the design.
- [src/option.ts](src/option.ts) is the first library file. It has eight functions
  and neither `yield*` nor instances. Its [task](docs/tasks/2026-12-28-option.md)
  has the record of the session.
- `Result` has nine functions, in [src/result.ts](src/result.ts) and two files beside
  it. Its [task](docs/tasks/2026-12-28-result.md) has the record of the session.
- The first sketch, `sketch/do`, is older. The prototype still imports `Option`,
  `Result`, `pipe` and the type classes from it.
- The 44 Lean theorems in `research/laws` describe an older model. They do not
  support the design. [Evidence](docs/evidence.md) says why, claim by claim.
- C2a and C2b have a proof for the current design, in
  [OwnsAtOnce.lean](research/laws/tracked/OwnsAtOnce.lean) and
  [Balance.lean](research/laws/tracked/Balance.lean). C1 to C5 are the core.

## Resume here

**State on 2026-12-28, at the fourth reset.** `main` is at `e3526a6`, 11 commits ahead of GitHub. The
drafts in `docs/tasks` that Git does not know stay out. `R` stands for
`~/Desktop/projects/cringle-runs`, and `S` for `/private/tmp/claude-501/s/311265365810/scratchpad`.

Do these in order.

1. **The push is approved** ([decision 91](docs/decisions.md)). Both reviews are done, for about
   400,000 tokens, and their fixes are in the commit of this page.
   - The second reader's verdict is FAILURE STANDS, for two failures. Status sentences on the pages
     were stale while the coordinator told Ethan that they were current. Four commits had no full
     `verify`. Its report found F49, which is fixed, and F50, which is open.
   - The prose review had one round, with 102 findings. No new auditor has read the rewrites.
   - After the push, fix F50 with a checkpoint where a clause throws. The trial is in `R/f50`. The
     model, the oracle, rule 8 and C3 change too, and Ethan reads the new C3 before its proof.
   - The push runs the comparison and the larger search on GitHub for the first time. Look at them.
2. **After the push, measure the checkpoint of F46.** Start `timings.yml` against `7a62e31`, which is
   the commit before it. That has to happen before the alpha. Still open from
   [decision 68](docs/decisions.md): a run with a planted slowdown, which needs a branch and an OK.
3. **The proof of C1b is done.** Commit it after the push (decision 91). The files are in
   `R/prove-c1b/files`, for `research/laws/tracked`. The coordinator rebuilt them against the
   claims here and planted three more mistakes, and the proof failed for each. The commit also
   updates the pages, and the gate in `tools/gates-status.test.mjs` says where. The proof of C3
   waits until Ethan has read its new form. The agent's report has its lemmas, in
   `R/prove-c1b/report.md`.
4. **Claims for Ethan to read.** C4 is the next one, then C1a, C1c, C1d and C5. Bring one at a time, in
   plain words beside the Lean, with what it does not promise. The reports are
   `R/attack-lean-4` and `R/attack-lean-5`. C0 needs an attack in its present form first. When a group
   of proofs is complete, write the dossier that the proof-dossier skill describes, for Ethan's
   second approval.
   To run `verify` on the Mac, run its parts side by side, and `closing 6` in four parts:
   `search.mjs closing 6 5 0/4` up to `3/4`. Run the gates alone. In zsh, `$a` does not split into
   words, so write `${=a}`.
5. **Task 2, one call style and `pipe`.** The page is `docs/tasks/2026-12-28-one-call-style.md`, and
   the trial is in `R/task2`. A fresh agent attacked both, and its report is
   `R/task2-attack/report.md`. The worst finding was that the trial lost the tag of an error written
   inside a `flatMap` callback. New signatures in the trial keep it, and generic helpers compile
   too (ruling 8 on the page). The section
   "For the coordinator" there lists what else to settle before the session. Run `bun run check` once in the
   tarlatan sandbox (decision 40), and then open the session.
6. **The alpha on npm** after task 2 ([decision 62](docs/decisions.md)). Ethan has to log in to npm.
7. **Done: the cost of generators in loops.** The session Hodos has the result, measured in CI.
   For each name, `fn` costs about 1,300 ns on Node, and a new `Program.gen` about 2,100. One
   `Program.gen` around the whole loop costs about 60. On Node, about 1,700
   `ensuring` blocks can be stacked before the call stack runs out. At `48b9571` it was about 4,000.
   The minimum in rule 11 is 500. On Bun, a program with no
   block got about 1.2 times slower since `48b9571`, and one run is all the evidence for that.
8. **Draft the page with the layers** ([decision 47](docs/decisions.md)), with the rule that data
   types never import programs, and small modules ([decision 64](docs/decisions.md)).
9. **After the session of task 2,** send the Skills session the proposal about work before a
   session. The first `Option` session had 9 findings in its first review and 3 corrections, for
   $4.96. `Result` had 3 findings and 2 corrections, for $6.08. The first wave used about 1.2
   million tokens, and the second about 1.2 million so far.

`R/wave1/literature.md` proposes sources for C2b and C3, and nobody has checked them. `R/type-classes`
has what Hodos said about type classes ([decision 61](docs/decisions.md)).

## Next, in this order

Stage 2 comes first ([decision 44](docs/decisions.md)). Ethan's
[standing permission](docs/backlog.md#delegation) covers the sessions of tasks 2 and 3,
which do not depend on stage 2.

The drafts of tasks 2 and 3 and their spike folders are in `docs/tasks` on Ethan's Mac,
and are not in Git yet. Load the tl-coordinator skill before a session. The wrapper is
`~/.config/tarlatan/tl-cringle`.

Agents prepared this work outside tarlatan ([decision 45](docs/decisions.md)). Their reports
are in `~/Desktop/projects/cringle-runs/wave1`.

1. **Stages 2 and 3, the claims and their proofs.** Steps 3 and 4 above have the state. C6 and C7 come
   after C0 to C5. They need the premise that one key type means one operation.
2. **`Option` and `Result` with one call style, and `pipe`.** The page is
   `docs/tasks/2026-12-28-one-call-style.md` and is not committed. It replaces
   `2026-12-28-option-unions.md`. The trial of all its changes and the 191 programs are in
   `~/Desktop/projects/cringle-runs/task2`. A fresh agent has attacked both. After the task comes the alpha on npm ([decision 62](docs/decisions.md)).
3. **The comparison with Lean.** The draft, `2026-12-28-lean-comparison.md`,
   works with its spike. `lean.patch` in
   `cringle-runs/wave1` brings it up to date with `Result`. The coordinator ran it on a fresh
   copy, and all 1,169 cases agreed. `literature.md` there has sources for C2b and C3, which
   nobody has checked.

## Waiting for Ethan

Ethan has no open question here. The commit of this checkpoint, with this page, decision 90 and the
[plan](docs/plan.md), can go with the fixes of the two reviews.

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
posted. F35 is fixed, so both can go on.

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
