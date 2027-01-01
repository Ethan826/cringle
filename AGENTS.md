Read VISION.md and the current note at the top of HANDOFF.md.
For delegated work, use smaller models for routine tests and tooling. Keep scopes disjoint.
Use Lean for laws where it helps. Separate model claims from observations
about TypeScript. Use American spelling and no emoji.
Ask before adding dependencies, publishing, or pushing.

## Commands

```sh
bun install --frozen-lockfile
bun run check    # formatting, prose, types, tests and the smaller searches
bun run proofs   # compiles the Lean models and checks their axioms
bun run verify   # both, and the full search
```

Use Bun to install, run scripts and run tests. The runtime witnesses also run
on Node, because users of the library will, and Node overflows earlier.

The full check runs on GitHub, and [a hook](tools/heavy-hook.py) refuses it on Ethan's Mac.
Green runs of `check.yml`, `search.yml` and `lean.yml` on the exact commit count as
`bun run verify`. Before you commit, run `bun run format:check`, `bun run prose`,
`bun run types`, `bun run gates` and the test files that the change needs. `verify` itself needs
Node 26, Bun, Python 3 and the Lean version in `research/laws/lean-toolchain`. The tinyeffect
study has its own install and runs by hand. Its README has the commands.

When a commit changes a rule or a finding, search every page for its number, such
as "rule 1" or F39, and read each match before you run `verify`.

When you merge text that was prepared before a rule or a finding changed, search the merged files for
its number too, and read each match. Git can merge a stale sentence without a conflict.

Before you commit words that say what a claim accepts, refuses or misses, write one small program or
trace for each such sentence, and try to break the sentence with it. Before a push that changes words
around a claim or a theorem, a fresh reader compares them with the Lean code.

When a page sums up a claim, go through the conditions in its Lean definition one by one. For each
condition that the summary drops, write the trace that breaks it.

Before you choose a fix for a defect, take the expected result of its test from a rule in the
design, and give the rule's number in the test. If no rule covers the case, ask Ethan.

When a claim gets an exception, add a machine to `mutants.txt` that uses the exception at every
step, and see a claim refuse it. Do this before you ask Ethan to approve the new words.

Before you settle a type, also write programs that it must refuse, and see the compiler refuse them.

When you fix a defect, run the new test and read why it fails. Apply the fix in
a later command.

For each fix, and for each design before you ask Ethan to approve it, list the ways in which a step,
a clause, a cleanup and a recovery can end, and run it with each one. Include a program that catches
the error. When you write new tests, plant mistakes in the code one at a time, and see a test fail for each.

After a fix of the runner, compare it with the Lean model while only one side has the fix. The
comparison has to report a difference. If it reports none, add programs that show one.

Before a timing comparison, run each case once and measure the planted slowdown on its own.

Before asking to commit a workflow, run each `run:` step locally, and list those that did not run.

When a stage or a part changes state, update the README in the same commit.

When you ask to push, list `verify`, the second reader and the prose review of each page, and say
which are done.

When a change makes a check accept more, say so in the request to Ethan: how many
runs it silences, one example, and the reason.

When a rule of the design changes, the request to Ethan lists each layer of evidence that the rule
needs, and says which are missing. Search the Lean definitions for the case that the rule changes, and
name a program on which the old model and the new code differ.

Before you propose a special case or state that outlives a run, write a program that tries to break
it, with two loaded copies and with other runs in between.

Before you ask Ethan to give up a guarantee or a feature, try to keep it. List what each option
keeps, and try to combine them. The request says what you tried and why each attempt failed. It
says "impossible" only with a reason that covers every attempt, and otherwise "I have not found
a way". If the request is about public types or behavior, a fresh agent first looks for a way to
keep what the request would give up.

When you suggest a new feature of the types to Ethan, say in the same message whether anyone has
searched for prior art.

In an agent's brief, limit the scope and the number of tool calls, because an agent cannot see its own token count. Before you
start agents, check that the budget covers the largest one so far, times the number that run or are about to start. When you give
Ethan a token figure, say what it counts.

## State

Ethan approved the [design](docs/design.md) on 2026-12-28. `src` has `Option`, `Result` and `pipe` so far,
and [HANDOFF.md](HANDOFF.md) says what comes next. The Lean files in `research/laws/tracked` have a model of the design, and proofs of eleven of its
twelve claims. The files in the folder above it are about an older model. Before you prove a new statement, write it down and have
Ethan approve it.

## Evidence

Follow the pyramid of proof in [docs/evidence.md](docs/evidence.md). A higher
layer never replaces a lower one, and a claim needs every layer whose rule
applies. Before you recommend evidence, open that page and list what it requires
beside what you propose. Label anything less as an exception, with the reason.

## Skills

The folder `.claude/skills` has copies from github.com/Ethan826/skills, and Codex
reads them through `.agents/skills`. Never edit a copy. To update them,
copy from a newer tag and rewrite `VENDORED.json`. Use
readable-functional-code for new TypeScript and proof-dossier for Lean.
Read [docs/code-style.md](docs/code-style.md) before you write TypeScript. It
adapts effect-v4 to a library without Effect, and it governs names.

## Records

- `docs/decisions.md` has Ethan's decisions with the date and Ethan's words.
- `docs/backlog.md` has open work and open questions.
- `docs/dependency-intake.md` has one entry for each dependency.

<!-- agent-baseline:start v6 -->
## Agent baseline

These rules hold in every session and every subagent. They live here
because skills load only when they trigger, and this file is always read.
The agent-baseline skill installs this block from its source file, so
change that file and reinstall.

- Own every failure you see: name it in your report, then fix it or file
  it. "Already broken" exempts nothing, and a check that fails and then
  passes on a rerun has still failed. Fix every instance of a pattern,
  including the ones nobody pointed at. Writing a limitation down instead
  of fixing it keeps the failure. Treat each check as a floor: never
  loosen a tolerance, weaken an assertion, or delete a test to get green
  (root-cause-debugging).
- When a check, a review, or the user finds a defect, or you find your own
  mistake, ask at once what let it through: which rule, skill, or gate
  should have caught it, and why it did not. Say so in your report, say
  where else it occurs, and fix that cause as well as the instance: name
  the test, script, or gate that now stops it. A promise, a note, or firmer
  wording for a rule that was already broken is not a fix. If the change
  needs approval, propose it in the report and ask
  (root-cause-debugging).
- When you find that you made a mistake, broke a rule, or reported
  something wrongly, in this session or in a step that your log records,
  you must open the retrospective skill before you commit. Where the skill
  is not installed, tell your human partner what you did and wait for
  their answer before you commit (retrospective).
- Never use an escape hatch: no lint-disable or type-checker suppression
  comments, no casts or non-null assertions to silence the compiler, no
  skipped or focused tests, no new allowlist entries, and no edits to
  checks or configs to get green. Overriding a rule on your own judgment
  is worse than a mistake, however good the reason. If a rule blocks you,
  stop and report the line and the rule.
- In coding practice, take the stricter option without asking. Product
  decisions, such as a threshold, a default, or behavior a user would
  notice, go to the human.
- Run the command that proves a claim before you make the claim
  (verify-before-claiming).
- You must run the humanized-prose-review skill on any prose that other
  people will read (a README, documentation, release notes, a pull request
  description) before you show it, commit it, or paste it into a task. Put
  the summary line of its linter beside the text. Prose with no summary line
  has not been reviewed. Running the examples on a page checks its facts,
  and says nothing about whether a reader can follow it. For a commit
  message, you must run the linter, with `--plain`. Where the skill is not
  installed, say that the prose is unreviewed.
- Stage explicit paths, never a directory. Leave the user's untracked
  files alone; they are the user's work in progress.
- Never push, publish, or file anything remotely without an explicit OK
  for that action. One OK covers one action. If CI or deploys are
  billed, batch commits and wait to be asked (landing-a-branch).
- If a tool call is denied, stop and quote the denial. Never reach the
  same effect another way, since that defeats the policy behind the
  denial. A message that only asks you to reshape a command
  is not a denial; follow it.
- Brief every subagent as if it sees only this file and its brief. Some
  harnesses pass memory or the conversation to a subagent and some do
  not, so never rely on either. Put the rules a subagent needs in this
  file or in its brief (dispatching-agents).
- Before expensive agent work, state the cost, and wait for a yes when
  the cost is large; the human pays for it. Answer status questions
  cheaply.
- Count a finding as captured only once it has a durable record, such as
  an issue. A chat message or an agent report does not count
  (decisions-as-issues).
- Use no emoji anywhere. Write words such as PASS and FAIL instead.
<!-- agent-baseline:end -->
