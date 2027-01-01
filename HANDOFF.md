# Cringle checkpoint, 2026-12-31

Read this page first, then the [plan](docs/plan.md) and the
[design](docs/design.md). If this page disagrees with `git log` or the files,
they are right.

## Where we are

**Start with [Resume here](#resume-here).** `Option`, `Result` and `pipe` are done, with one call style. The [design](docs/design.md) and the [evidence standard](docs/evidence.md) are
approved. The Lean model of the design has twelve claims, C0 to C5. Eleven of them are proved.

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

**State on 2026-12-31, in the evening.** `main` is at `db24460`. All work since then is on the local branch `rule-10`, and nothing
of it is on GitHub. The last commit that passed all runs is `79c1328`. The commits after it change pages, comments and the folder
of task 2. `R` stands for `~/Desktop/projects/cringle-runs`. The other files that Git does not know in `docs/tasks` stay out.

Ethan wants short messages in plain words, with the decision first, and no heavy work on the Mac.

**Two tracks go on at the same time** ([decision 138](docs/decisions.md)). Agents and launches of an old session do not survive
a reset, so first look at what each one left.

### Track A: the proof of C0

C0 says that a run does what its program says. Ethan approved it as the statement to prove. Do not change it. The work is in
`R/prove-c0`, and nothing of it is in the repository yet.

1. Read `design.md` there. C0 follows from 17 statements in `CzeroPlan.lean`, which was compiled and checked. Five are proved:
   `noInput`, `bindFits`, `foreverFits`, `linesFit` and `handleFits`. The shared lemmas in `CzeroEvents.lean` and
   `CzeroSteps.lean` are proved too (run 53067192515). Twelve statements are open, and none turned out to be false.
2. Three agents prove the rest since 20:19, each in its own folder `a`, `b` or `c`, by `brief-phase2.md`. Look at the `notes.md` and the
   newest files there. They do not survive a reset, so send a new agent with the same brief for what is open. **B is done:** `tryCatchFits`, `tryFinallyFits` and
   `callFits` are proved and checked, in `b`, with the shared file `CzeroLeaves.lean`. B used 140,000 tokens.
   **A is done:** `stopFits`, `hostFits`, `acquireFits`, `finalizerFits` and `askFits` are proved and checked, in `a`. A used 168,000
   tokens. C used 190,000 and stopped. It proved `recoverFits`, in `c` (run 53069614140). A
   fourth agent proved `ensuringFits` and `scopedFits`, in `CzeroTidy.lean` and `CzeroScoped.lean` there (runs 53076836456 and 53076718466), and the
   coordinator checked both. So 16 of the 17 are proved. A fifth agent proved `wholeRunFits`, in `w`
   (runs 53079770184 and 53079675140). **All 17 are proved, and C0 follows from them** (run 53080162568, made by `all/all.py`). That run assumes the 17, and each
   one has its proof in a run of its own. No run has compiled every file with every proof.
   No single run has compiled all of A's files with all their proofs, since the draft is too large for GitHub. The run on a `check/` branch
   does that.
3. `send.sh` now has a lock, so agents that send at the same time get their own runs. A draft with `NoErrorIsLost` is too large, so C
   proves what it needs from there in a separate file.
4. Next, as Ethan allowed in [decision 142](docs/decisions.md), the coordinator moves the files into `research/laws/tracked`, adds them to `build.sh` and `Axioms.lean`, updates the pages,
   and asks Ethan for the commit and for a run on a `check/` branch.

**All token figures on this page for the proof are too low.** The number that Claude Code reports for an agent is the size of its last context. The
coordinator took it for the whole use until 2026-12-31. By that number, the proof used 1,062,000, which is 12,000 over the limit of 1,050,000
([decision 141](docs/decisions.md)). The last five agents really sent and wrote 964,000 new tokens, and read 6.9 million from the cache. Nobody has counted the
first two phases this way. Start no more agents on the proof without Ethan.
Lean runs only on
`proof.yml`, which Ethan allows as often as a proof needs. Its branch `main` has the old model, so always bundle the files. The
scripts are in `R/prove-c0` and `R/kit/bundle.py`.

### Track B: task 2, one call style and `pipe`

Done: the session is closed, and the code is committed on `rule-10`. Its [page](docs/tasks/2026-12-28-one-call-style.md) has the record. What is left:

1. Push that commit to a throwaway branch `check/one-call` for `check.yml`, `search.yml` and `lean.yml`, and delete the branch when they are green
   ([decision 139](docs/decisions.md)).
2. Time `pipe` on GitHub against the trial. Also time it against fp-ts and Effect. That needs a workflow that Ethan has seen. The README has
   times for `flatMap` from before this task.

### After the two tracks

1. Before the push of `rule-10` to `main`: the full runs on its last commit, a reader for the changed words and statements, and Ethan's OK.
   Nobody has read the rewrite of `docs/layers.md`.
2. The folders and the gate of the [layers](docs/layers.md) ([decision 125](docs/decisions.md)), right after task 2.
3. The alpha on npm ([decision 62](docs/decisions.md)). Ethan has to log in to npm.
4. New words for C7, since two operations may have one key. Then C6 and C7.
5. The dossier of the proofs, for Ethan's second approval. The vendored skills may go to v8.0.0 once C0 is settled
   ([decision 123](docs/decisions.md)).
6. The comparison of `Option` and `Result` with Lean. The draft is `docs/tasks/2026-12-28-lean-comparison.md`, and `lean.patch` in
   `R/wave1` brings it up to date with `Result`.
7. F59 waits for a replacement of the counter and the flag ([findings](docs/findings.md)).
8. After task 2, send the Skills session the proposal about work before a session.

Small things that are open:

- From the third attack on C0b (`R/attack-c0b-third/report.md`): two planted mistakes about a failure of the runner at an
  unanswered request, and a moment in the search where the runner fails at a request.
- For C0: plants B1 to B8 of `R/attack-c0/cmpplants.py`, and plant (e) of C1d, a plain `finally` in `Stoppable`, with a control.
- Nobody but the coordinator has read the last change in `exits.ts`, in `reportCut` (`R/read-f56/report.md`, part 3).

### What the last attacks found

On 2026-12-31 the attack on C0 ran on the present model (`R/attack-c0-third`). C0 refused none of 845,458 traces from 320,000
programs. Of 4,644,848 altered traces it accepted 185,760: 185,476 are runs of the program, and 284 end inside a step. Two broken
readers of C0 were both detected, one of them by only 5 traces. The attack on C0b found no wrong machine that passes every claim
and that no limit mentions. The prototype and the model agree on 113,127 runs.

**Heavy runs go to GitHub** ([decisions 99, 101 and 102](docs/decisions.md)). Push finished work to a throwaway branch such as
`check/c1d`, if Ethan has approved it. Wait for `check.yml`, `search.yml` and `lean.yml` on that exact commit, read each job, and delete
the branch. Green runs count as `verify` and take about 20 minutes. No Lean build, search or planted mistake runs on the Mac,
even a small one, and [a hook](tools/heavy-hook.py) refuses them. Give agents the same rule.

## Waiting for Ethan

Nothing blocks the work. The coordinator has these proposals from its retrospectives for Ethan:

1. `AGENTS.md`: after a fix, undo each part of it by itself and see a check fail.
2. `AGENTS.md`: a decision that changes how code is written changes `docs/code-style.md` in the same
   commit.
3. `bun run prose` also lints the comments of the Lean files.
4. The hook for commits asks for a record of `verify`, or of the green runs on GitHub, for the tree.
5. A better verdict for the timings, before the alpha ([backlog](docs/backlog.md)).
6. When a rule needs a second exception, first look for a rule that needs none.
7. Each request that changes the words of a claim has a table: each sentence, the trace that tried to break it, and the result.
8. tl-coordinator: run the scripts of a trial from the task folder before the commit, and see each one fail once.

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

- The library knows an error by its value. So one value that is thrown twice can get a wrong place, and
  four fixes of that (F44, F49, F54, F56) each left another case. Rule 5 promises nothing there now. Do not
  repair more of it. The trial that follows each error through the generators is in `R/order-f57`.
- To see whether a check finds a defect, put back that defect alone. The search prints five kinds of
  disagreement, and one defect can hide another.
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
