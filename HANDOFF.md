# Cringle checkpoint, 2026-12-28

Read this page first, then the [plan](docs/plan.md) and the
[design](docs/design.md). If this page disagrees with `git log` or the files,
they are right.

## Where we are

**Start with [Resume here](#resume-here).** `Option` and `Result` are done, and no tarlatan
session is open. The [design](docs/design.md) and the [evidence standard](docs/evidence.md) are
approved. The Lean model of the design has eleven claims, C0 to C5. Ten of them are proved.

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
- All claims but C0 have a proof for the current design. The files are in the table of the
  [tracked README](research/laws/tracked/README.md), such as
  [ExitIsRight.lean](research/laws/tracked/ExitIsRight.lean),
  [FiniteEnds.lean](research/laws/tracked/FiniteEnds.lean),
  [MakesSense.lean](research/laws/tracked/MakesSense.lean),
  [NoErrorIsLost.lean](research/laws/tracked/NoErrorIsLost.lean),
  [LooksInTime.lean](research/laws/tracked/LooksInTime.lean),
  [ClosesQuietly.lean](research/laws/tracked/ClosesQuietly.lean),
  [OwnsAtOnce.lean](research/laws/tracked/OwnsAtOnce.lean) and
  [Balance.lean](research/laws/tracked/Balance.lean). C1 to C5 are the core.

## Resume here

**State on 2026-12-29, at the fifth reset.** GitHub has `f7030f1` on `main`. Thirteen local
commits come after it, up to `5bf4db0`. All three workflows passed on that commit, on a throwaway branch
that is deleted. After that come the findings F53 to F55 (`92d4117`) and the hook (`7ef11e7`). The drafts in `docs/tasks` that Git does not know stay out. `R` stands for
`~/Desktop/projects/cringle-runs`.

Of the eleven claims, all but C0 have a proof for the Lean model.

**Heavy runs go to GitHub** ([decisions 99, 101 and 102](docs/decisions.md)). Push finished work to a
throwaway branch such as `check/c1d`, wait for `check.yml`, `search.yml` and `lean.yml` on that exact
commit, and delete the branch. Green runs count as `verify`. It takes about 14 minutes, and the Lean
part is the longest. Nothing compute-heavy runs on the Mac, also if it is small: no Lean build, no
search and no planted mistake ([decision 102](docs/decisions.md)). Give agents the same rule.

Do these in order.

1. **The proof of C1d** ([decisions 100 and 102](docs/decisions.md)) has a local commit,
   `5bf4db0`. All three workflows passed on it on GitHub, and the branch is deleted. The agent planted five mistakes, and
   its log for the fifth, a plain `finally` in `Stoppable`, is empty. The report says that
   `Regions.lean` rejects it. Nobody has confirmed that, so run it again on GitHub with a control.
2. **C0** ([decision 98](docs/decisions.md)). The attack found no run that C0 refuses, and wanted four
   changes (`R/attack-c0/report.md`). They are in a copy, `R/c0-repairs/research`, and get a
   commit of their own after C1d:
   - `reads` listens for a cancellation only where a step of the machine starts. Before, it accepted
     1,319 traces that the machine cannot have, in a sample of 696,288. Now it accepts none, and
     the same 18,945 real runs. Three guards in `RejectsErrors.lean` cover it, and two lines of
     `mutants.txt` changed with it.
   - The comment on C0 and the Limits say what no claim can see, and that the model differs from rule
     5 in one case (F44).
   - Still open: a small new claim that ties a trace to the world. It says that the trace has the first
     cancellation of the world, and that each `ended` has the reply of its input. Draft it, plant
     A1, A2, A3 and A5 of the attack, and propose it to Ethan.
   - For GitHub, with a temporary workflow that Ethan sees first: the full-size attack on the stricter
     reader, `R/attack-c0/cmpplants.py` for the mistakes in both files (B1 to B8), and 9 of the 15
     lines of `mutants.txt` that change both files. The other 6 passed.
   The attack estimates 450,000 to 700,000 tokens for a proof of C0, in two sessions.
3. **The next push to `main`** has the proofs of C1a to C1e, C3, C4 and C5, the fixes of F50 to
   F52 and `check.yml`. A fresh agent has read F50 (`R/read-f50/report.md`). The second
   reader of F51 and F52 found F53 to F55 (`R/read-f51/report.md`). They are fixed (`7d1b313`, green on GitHub), each with
   a test, and the search has such tags now. Commit `5e5b605` has
   them, and it is green on GitHub. On the code of `92d4117` the new sets report 5,344 and 12,630
   disagreements (`R/tags-old`). With F53 or F54 put
   back alone, `randomtags 90000` finds each. The reader of
   these fixes (`R/read-f53/report.md`) found F56, which is fixed, and F57, for which rule 5 changed (decision
   108). The oracle still pins one place for an error that is thrown twice, so another seed of `randomtags` may
   report F57. If it does, show Ethan how many runs a looser oracle would silence. The texts for C0 in
   `R/c0-repairs` still quote the old rule 5. Then the push needs a second reader for the new
   fixes, a prose review of the pages that changed since `f7030f1`, and an OK. Nobody
   has reviewed the comments of the new Lean files.
4. **The dossier.** When C0 is settled, write the one that the proof-dossier skill describes, for
   Ethan's second approval of the proofs.
5. **Task 2, one call style and `pipe`.** The page is `docs/tasks/2026-12-28-one-call-style.md`, and
   the trial is in `R/task2`. A fresh agent attacked both, and its report is
   `R/task2-attack/report.md`. The worst finding was that the trial lost the tag of an error written
   inside a `flatMap` callback. New signatures in the trial keep it, and generic helpers compile
   too (ruling 8 on the page). The section
   "For the coordinator" there lists what else to settle before the session. The two rows of the code style are changed (`6a1fd7b`). `bun run check` took 90 seconds on the busy Mac, and the limit of `tl check` is 300. Run it once in the tarlatan sandbox (decision 40), and then open the session.
6. **The alpha on npm** after task 2 ([decision 62](docs/decisions.md)). Ethan has to log in to npm.
7. **Done: the cost of generators in loops.** The session Hodos has the result, measured in CI.
   For each name, `fn` costs about 1,300 ns on Node, and a new `Program.gen` about 2,100. One
   `Program.gen` around the whole loop costs about 60. On Node, about 1,700
   `ensuring` blocks can be stacked before the call stack runs out. At `48b9571` it was about 4,000.
   The minimum in rule 11 is 500. On Bun, a program with no
   block got about 1.2 times slower since `48b9571`, and one run is all the evidence for that.
8. **Draft the page with the layers** ([decision 47](docs/decisions.md)), with the rule that data
   types never import programs, and small modules ([decision 64](docs/decisions.md)). The coordinator told
   Ethan on 2026-12-29 that it would start, and has not.
9. **After the session of task 2,** send the Skills session the proposal about work before a
   session. The first `Option` session had 9 findings in its first review and 3 corrections, for
   $4.96. `Result` had 3 findings and 2 corrections, for $6.08. The first wave used about 1.2
   million tokens, and the second about 1.2 million so far.

The sources for C2b and C3 are checked (`R/check-sources/report.md`). `R/type-classes`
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

1. **Stages 2 and 3, the claims and their proofs.** Steps 1 to 4 above have the state. C6 and C7 come
   after C0 to C5. They need the premise that one key type means one operation.
2. **`Option` and `Result` with one call style, and `pipe`.** The page is
   `docs/tasks/2026-12-28-one-call-style.md` and is not committed. It replaces
   `2026-12-28-option-unions.md`. The trial of all its changes and the 191 programs are in
   `~/Desktop/projects/cringle-runs/task2`. A fresh agent has attacked both. After the task comes the alpha on npm ([decision 62](docs/decisions.md)).
3. **The comparison with Lean.** The draft, `2026-12-28-lean-comparison.md`,
   works with its spike. `lean.patch` in
   `cringle-runs/wave1` brings it up to date with `Result`. The coordinator ran it on a fresh
   copy, and all 1,169 cases agreed.

## Waiting for Ethan

Nothing blocks the work. The commit of this checkpoint, with this page and decisions 101 and 102, goes with the
proof of C1d. The coordinator has these proposals from its retrospectives for Ethan:

1. `AGENTS.md`: after a fix, undo each part of it by itself and see a check fail.
2. `AGENTS.md`: a decision that changes how code is written changes `docs/code-style.md` in the same
   commit.
3. `bun run prose` also lints the comments of the Lean files.
4. The hook for commits asks for a record of `verify`, or of the green runs on GitHub, for the tree.
5. A better verdict for the timings, before the alpha ([backlog](docs/backlog.md)).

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

The full check runs on GitHub, as [Resume here](#resume-here) says.
[A hook](tools/heavy-hook.py) refuses the heavy commands on this Mac, `bun run check` among them.
These are quick and stay here: `bun run types`, `bun run gates`, `bun run prose`,
`bun run format:check`, `bun run witnesses` and one test file at a time.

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
