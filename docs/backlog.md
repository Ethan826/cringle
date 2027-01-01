# Backlog

The approved [plan](plan.md) sets the order of work. The list under "Next"
holds what came before it, for reference.

## Next

1. Review the [outcome definitions and laws](../research/laws/outcomes.md)
   with Ethan. Decide whether an enclosing catch should receive the
   original exception when cleanup also fails. Decide how to classify
   typed cleanup stops and release failure after inner success.
   After approval, prove the outcome laws and compare examples on both
   runtimes. Keep the [acquisition revisions](../research/laws/acquisition.md#review-before-proof)
   separate until the scope and cancellation rules have approval.
2. Decide how deep programs may nest. The limits measured so far are in
   `sketch/do/README.md`. `Option.gen` blocks overflowed earlier, at 3,000
   levels.
3. Decide whether a program may catch an exception that a handler's clause
   throws. Today its blocks close and the exception escapes. The
   [isolated prototype](../research/laws/outcomes.md#cringles-current-sketch-and-the-isolated-prototype)
   tries sending that exception back to the suspended request.
4. Decide how to represent prices and totals. The [comparison](../research/laws/README.md#direct-comparison-with-typescript)
   found a rounding error even when both inputs were safe integers.
   Check the product too, or use exact arithmetic.
5. Write a design for Ethan to approve.

## Settled by the price experiment

- A handler can remove one request from the type and add its own.
- `finally` runs when other handlers sit between the block and the stop.
  A request there is refused during early exit ([F1](findings.md)).
  `sketch/effects.ts` and tinyeffect still lose it.
- `Result.succeed` widens with a leftover `Failure<never>` in the type.
  `Program.succeed` avoids it. Making `Result.succeed` precise is open.

## Candidates from Hodos

- Try `Option.fromNullishOr`, `match` on both types and `Result.mapError`
  in the parser. Keep missing values distinct from domain errors.
- Try `flow` and `identity` when composing functions without an initial value.
- Compare `all` with `validateAll` before choosing collection behavior.
  Use a lazy input to check when traversal stops. Keep error accumulation
  separate from the function-first `ap` we use for monadic sequencing.
- Write the lint rule for a plain `finally` in a program ([decision 67](decisions.md)). It
  forbids `yield*`, `throw`, `return`, `break` and `continue` there. It cannot see a plain
  function that throws.
- With the rule for `finally`, write a rule for users that warns if a loop calls `run` once for each item
  ([decision 124](decisions.md)). It finds calls of `run` and `runSyncExit` that were imported from Cringle, in a loop or
  in a callback of a method such as `map` or `forEach`. The message points to
  [the front page](../README.md#run-once-outside-the-loop).
  - It is a warning that a user can turn off, since a result for every item needs a run for each.
  - It leaves `runPromiseExit` alone at first. A server may need one run for each request.
  - It misses a `run` inside a helper that the loop calls.
  - Before writing the rule, search for prior art, such as the tools of Effect. Then ask Ethan how to ship the
    rules, and whether ESLint may be a dev dependency for their tests. The `finally` rule comes first,
    because it prevents wrong behavior.
- With those two lint rules, write one for the keys of operations ([decision 128](decisions.md)). It reports two operations with one
  key, a key that does not start with the name of its package, and a call of `operation` inside a function (rule 10 of the
  design). A trial found duplicate keys and calls inside a function, by the import and
  the type of the key. It did not try the name of the package. The rule sees only the files
  that it reads, so it cannot see a clash between two packages.
- Later, consider schemas for decoding unknown input. Decide which
  conversions lose information before choosing round-trip laws.

The sketch already adapts Hodos's type class instances and law checks.
For further ports, keep the existing generator protocol and the notices
from each source.

## Purity and labels

These come from [decision 79](decisions.md), and we do none of them before the alpha.

- A way to declare that an operation is an environment, so that only `provide(config, value)`
  can answer it. Asking twice then gives the same value. It needs a short design with that law.
  In a trial, a type for plain data refused a value with a function in it and accepted an
  ordinary config. Try whether `provide` can also hand out a read-only type.
- Operations for the clock, random numbers and logging, so that code which declares its outside
  work is also short. Each one is a value to import, and its string key stays inside ([decision
  81](decisions.md)).
- If a generic `traverse` comes ([decision 61](decisions.md)), build it from the type class, and never
  from `gen`. A generator continues at most once, so a `traverse` built on `gen` is wrong when the
  effect is itself a list.
- A test helper that runs a program twice with the same answers, while `Date.now`, `Math.random`
  and `fetch` throw, and compares the two runs. It can find mistakes, but it cannot show that
  there are none.
- A lint rule that allows `sync` and `promise` only in handlers and in files that a project
  names as its edge. The types of other code then list operations such as `Clock`, and not `IO`.

## If code comes from Hodos

Copy from a commit such as `ca0736f` (release 1.1.2) and bring the notice in
`THIRD_PARTY_NOTICES.txt`, since parts follow Effect's definitions. The
Hodos session warns that its `all` looks at every result, where Effect stops
at the first failure.

## Delegation

On 2026-12-28 Ethan gave this permission: "then you have standing permission to
go through the full Tarlatan nominal session with the standing rules of Hodos,
Heald, etc." Those rules come from the "Delegation" section of Heald's backlog
and from the Hodos plan of 2026-12-21.

| Step | Rule |
| --- | --- |
| A task review, a local commit of the revised task, `session open`, `implement`, the check | No need to ask |
| Review and correction rounds, up to the session's limit of two corrections | No need to ask |
| `--waive` and `--attest` on these launches | Covered |
| A product decision | Ask first |
| `session close --finished`, a commit of the session's code, each push | Ask first |
| A change of release or of the tarlatan configuration | Ask first |
| A live run outside the loop | Ask first. The probe in decision 28 has its OK. |
| Findings after the first gate review that are all minor | Overrule them and record them here |
| More rounds than the limit | Ask first |

The rules about CI branches did not apply while Cringle had no CI. Since
[decision 68](decisions.md) it has two workflows, for the slow search and for timings. The
rules still do not apply, because work is ready when `bun run verify` passes on the Mac
([decision 70](decisions.md)).

## Gaps in the gates and tests

The five gaps from the `Option` session were closed with `Result`. The task about one call style
closed two more.

| Gap | Fix |
| --- | --- |
| The gate for 250 lines skips `sketch`. Four files there are over the limit: `tracked/tracked.mjs`, `tracked/adversarial.mjs`, `do/scopes.mjs` and `do/async.ts`. | Ethan allowed this for a time only ([decision 49](decisions.md)). When a part of the sketch moves to `src`, split its tests or delete them. When programs are in `src`, the gate covers `sketch` or `sketch` is gone. |
| `tools/gates.test.mjs` cannot see that a test file of a gate has lost some tests or is empty. | Pin the number of tests, or their names. |
| The slow search in GitHub Actions compares numbers of programs. If one program replaces another, the count stays the same. | Compare a hash of the programs, if that ever matters. |
| The timings miss most small slowdowns. In a run on GitHub on 2026-12-29 we planted a slowdown in six cases on each runtime. The timings reported five of the twelve, and missed one of 1.31 times ([timings](../research/timings.md#a-planted-slowdown)). A verdict needs the same answer in all ten rounds, so one noisy round hides a slowdown. | Try a verdict that allows one or two rounds to disagree, with more rounds, and give each row a range. Repeat the planted run. Do this before anyone relies on "no difference shown". |
| The search hardly tests errors that are compared by identity. F44, F45, F49 and F51 to F57 were all in this area. Our first fixes of F44, F45, F54 and F55 were each wrong in a case that the search did not have or did not reach. Since F55 the search has stops whose tag throws, all with one error. It still has no plain `throw` or step that throws a shared error. | Add a leaf that throws one shared error object. The library cannot tell some of those throws apart ([F44](findings.md)), so decide first what the search leaves out. |
| A loop that a plain `finally` lets go on never ends after a cancellation ([F48](findings.md)). | The lint rule comes first. If somebody meets this in practice, look at the trial in `cringle-runs/rule8` on Ethan's Mac. It leaves such a program after 501 attempts to close it. |
| In the Lean searches, no step is rejected with a `CleanupError`. A planted machine that waits forever after such a rejection passed all 15 searches, and only the proof of C1e refused it. | Let the random searches reject steps with errors that look like the ones of the library. |
| Each of the five parts of C1a has a planted mistake that breaks only that part. The parts of C3, C4 and C5 have none that anybody chose for this. | Plant one for each part, and add the ones that the searches find to `mutants.txt`. |
| C2b counts the start of a release. Only C0 covers two more facts: the code of a release runs once, and `addFinalizer` always hands over its cleanup. | Look for a small claim once C0 is settled. |
| The test that more arguments change nothing compares two results by their contents. So it misses a step that copies its subject only when the function got more than one argument. Both of its calls also pass 0 as the second argument (F15 of the session of task 2). | Compare by identity where a function passes its subject or the callback's result through. Use a second argument that is not 0 too. |
| `src/data/option.ts` and `src/data/result.ts` re-export names from other files, with no comment at those lines. The comments are at the declarations (F16 of the same session). | Look at what an editor and the docs on npm show for these names before the alpha, and add comments if something is missing. |
| One test of the types of `pipe` uses `"x" as const`, and the task allowed no cast (F17 of the same session). | Use a variable that is declared with the type `"x"`. |
| The layers gate stops with a `TypeError` if a file has an empty path in single quotes, as in `/// <reference path='' />`, and prints no other failure. TypeScript 6.0.3 throws that error, and `tsc` stops in the same way. The gate and `tsc` both exit 1, so nothing passes by mistake (F11 of the layers session). | When someone next changes the gate, catch the error for that file alone, and add a test with a failure in a second file. |
| There is no skill that teaches agents to use Cringle. | Write one after the alpha on npm, when Ethan has settled the names. Start with one `run` around a loop, and with cleanup in `ensuring`. |
| No linter reads the workflows. `actionlint` is not installed. A test compares the parts of `search.yml` with the list, and nothing else checks the files before a push. | Look at the first run on GitHub, and then decide whether to add `actionlint` ([decision 70](decisions.md)). |
| The second reader of the CI work ran `git commit` in a temporary repository, and the hook for retrospectives refused it. The hook should leave other repositories alone. | Reproduce it, and then fix `tools/retro-hook.py`. |
| One run of stacked `ensuring` or `scoped` blocks takes time that grows with the square of the depth. On Bun, 4,000 `ensuring` blocks took 2.8 seconds on the busy Mac. | Decide whether rule 11 needs a limit on time as well as on depth. |
| We check types with TypeScript 6.0.3 only. Six scripts load the compiler as a library: `tools/tags.mjs`, `tools/tsdoc.mjs`, `tools/pipes.mjs`, `test/programs.mjs`, `test/readme.test.mjs` and `sketch/tracked/search/compiled.mjs`. The Tarlatan session reported on 2026-12-29 that version 7.1.2 no longer offers that library from its main entry, and that both versions work side by side in its project. We have not tried 7. | After the alpha, ask Ethan about a trial: keep 6 for the scripts and the type tests, and add 7 as a separate check of the types. It needs a new dependency. In the trial of Tarlatan, `node_modules/.bin/tsc` became version 7, so each script has to name the version that it runs. |
| An unreadable file stops a gate before it prints what it found so far. The gate still exits 1. | Decide whether that matters. |
| Nobody has run the tests of `tools/retro-hook.py` in tarlatan's sandbox. `bun run check` runs these tests. They create Git repositories in a temporary folder, which the sandbox may refuse. | Try `bun run check` there before the next session. Ethan approved this trial. |

## Tarlatan enrollment

Done on 2026-12-28, with release v0.3.18. The configuration is
`~/.config/tarlatan/cringle.json` and the wrapper is
`~/.config/tarlatan/tl-cringle`. The state is in
`~/Desktop/projects/cringle-state` and the worktree in
`~/Desktop/projects/cringle-wt/work`. Since 2026-12-31 agents may run `bun run types`,
`bun run tests`, `bun run gates`, `bun run prose`, `bun run format` and `bun run format:check`, and `tl check` runs all of these but `format`. The heavy
ones, such as `bun run check`, run on GitHub. Ethan signed in to Codex for this
project.

Before a task review or a session, move the worktree to the commit that holds the
task, and copy `node_modules` again if `bun.lock` changed. A task needs a stated
input domain, settled rulings and tests that can fail.
