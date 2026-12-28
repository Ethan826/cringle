# Cringle checkpoint, 2026-12-28

Read this page first, then the [plan](docs/plan.md) and the
[design](docs/design.md). If this page disagrees with `git log` or the files,
they are right.

## Where we are

**Work resumed on 2026-12-28 after a reset between two waves of agents.** Start with
[Resume here](#resume-here). `Option` and `Result` are done, and no tarlatan session is
open.

Stage 1 is over, and the [design](docs/design.md) and the
[evidence standard](docs/evidence.md) are approved. A draft of the Lean model and of the
statements for C1a to C5 exists. Nothing in it is proved, and Ethan has not read it.

- [sketch/tracked](sketch/tracked/README.md) is the prototype. It follows the rules of
  the design, except for [F35, F36, F38 and F40](docs/findings.md).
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

## Resume here

Local `main` is ahead of GitHub, and `git status` says by how much. Commit
`0dfcb01` has decision 50, the changes to the design, F38 and the link `lean-toolchain`
([decision 51](docs/decisions.md)). The drafts of the two tasks in `docs/tasks` stay out of Git.

Both drafts are finished, and the coordinator repeated their main checks. All paths here are
below `~/Desktop/projects/cringle-runs/wave2`.

| Draft | Folder | State |
| --- | --- | --- |
| Lean model and claims after [decision 50](docs/decisions.md) | `model-final`, with `report.md` | The build passes, four searches find no faults, and all 31 planted defects are rejected. Nothing is proved except that the old wording of C3 is false. |
| Types of `Option` and `Result` with two call styles | `types`, with `types-report.md` | Replaced by decision 54. Its overloads for unions and its tests are still useful. |
| Trial with one call style, and a tagged error | `unary`, with `README.txt` | A trial. It has no TSDoc, and nobody has converted the old tests. |

[F39 and F40](docs/findings.md) are new. F39 is fixed in the prototype and in
rule 1. The Lean model still allows it, so C1b and C3 can be stricter. The statements need repair first (step 2).

Ethan approved each step here, except where it says to ask.

1. **Done: finish both drafts.**
2. **Run the second wave,** with fresh agents. The first
   has attacked the Lean statements. C1b and C3 are false as written, and C1a, C2a, C2b, C4 and
   C5 are too weak. Its report and files are in `cringle-runs/wave2/attack-lean`.
   One attacks the types. One looks for false statements in the finished task page, which
   the coordinator writes first. The estimate for Ethan was 500,000 to 800,000 tokens or a
   little more. The two drafts have used part of that.
3. **Bring the Lean statements to Ethan.** Prove nothing before Ethan approves them.
4. **Fix F35, F36, F38 and F40 in the prototype,** each with a test that fails first. Add
   `ensuring`, `scoped` and a recovery inside a `finally` to the search
   ([decision 46](docs/decisions.md)). In the trial on Effection, the cure for a lost error was to
   let it leave by itself, without the last marker.
5. **Draft the page with the layers** of the decision-core architecture, as Hodos has it, with
   a gate for imports ([decision 47](docs/decisions.md)). The closing protocol becomes a pure
   function from a state and an event to a state and a command, so that it can be compared
   with the Lean model. Ethan approves the page.
6. **Run `bun run check` once in the tarlatan sandbox** (decision 40), then open the session for
   task 2 below.
7. **Before the next push:** one prose review of the new text, and a second reader for the code.
   Ask Ethan for the push, after the fix of F35.
8. **After the session of task 2,** send the Skills session a proposal about work before a
   session, with the numbers, whichever way they come out. The first `Option` session had 9
   findings in its first review and 3 corrections, for $4.96. `Result` had 3 findings and 2
   corrections, for $6.08. The first wave used about 1.2 million tokens.

`literature.md` in `cringle-runs/wave1` proposes sources for C2b and C3. A fresh agent checks
them before Ethan hears a proposal to move C2b to rule 4. Its strongest source is a
Coq proof for C++ (POPL 2012, theorem 16) that leaves out a release that fails.

## Next, in this order

Stage 2 comes first ([decision 44](docs/decisions.md)). Ethan's
[standing permission](docs/backlog.md#delegation) covers the sessions of tasks 2 and 3,
which do not depend on stage 2.

The drafts of tasks 2 and 3 and their spike folders are in `docs/tasks` on Ethan's Mac,
and are not in Git yet. Load the tl-coordinator skill before a session. The wrapper is
`~/.config/tarlatan/tl-cringle`.

Agents prepared this work outside tarlatan ([decision 45](docs/decisions.md)). Their reports
are in `~/Desktop/projects/cringle-runs/wave1`.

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
   - [F35 to F38](docs/findings.md) are new. The model shows F35, F36 and F38 as differences
     from the prototype.
   - A second agent then tries to break the statements. Lean checks a proof against its
     statement, and cannot tell whether the statement says what we mean.
   - C6 and C7 come after. They need the premise that one key type means one
     operation.
2. **`Option` and unions of options.** The draft, `2026-12-28-option-unions.md`,
   needs these changes before its Codex review.
   - Take the types from `cringle-runs/wave2/types`, which replace the first draft in `wave1`.
   - Take the test table from `cringle-runs/wave1/attack.md`. It has 74 ordinary programs that fail
     today. The coordinator ran four of them again.
   - The session may change how the functions read their arguments, so that
     `reduce(O.map, start)` is refused or fails with a clear error. The new types of `Result`
     ship only together with that ([decision 49](docs/decisions.md)).
   - [Decisions 52 to 56](docs/decisions.md) change this task. Every function with a callback
     has one call style, and this replaces the direct forms in `wave2/types` and its check of
     the argument count. Start from the trial in `cringle-runs/wave2/unary`, whose README has the
     numbers, and from `cringle-runs/wave2/type-variants` for the small fixes.
   - Allow the implementer to change `src/result-map.ts` and the tests of `Result`. Ask
     for a comment that explains the limit of decision 38, and for a test that each
     callback gets the same object that the result contains.
3. **The comparison with Lean.** The draft, `2026-12-28-lean-comparison.md`,
   works with its spike. `lean.patch` in
   `cringle-runs/wave1` brings it up to date with `Result`. The coordinator ran it on a fresh
   copy, and all 1,169 cases agreed. `literature.md` there has sources for C2b and C3, which
   nobody has checked.

## Waiting for Ethan

1. May the coordinator have the Lean statements repaired, before anyone proves them?
2. What is the exit when plain code throws the abort reason, with no block around it?
   Point 4 of [decision 50](docs/decisions.md) can be read both ways.
3. May rule 1 name the case in [F41](docs/findings.md)?

`pipe` takes at most nine steps ([decision 58](docs/decisions.md)). The trial is in
`cringle-runs/wave2/pipe`.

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
