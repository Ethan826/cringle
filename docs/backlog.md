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
- Later, consider schemas for decoding unknown input. Decide which
  conversions lose information before choosing round-trip laws.

The sketch already adapts Hodos's type class instances and law checks.
For further ports, keep the existing generator protocol and the notices
from each source.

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

The rules about CI branches do not apply, since Cringle has no CI.

## Tarlatan enrollment

Steps 1 to 3 are done, with release v0.3.18. The state folder exists and holds a
Codex home, where Ethan has signed in. The
[task](tasks/2026-12-28-option.md) goes to a Codex review next. Ethan approved
steps 1 to 5 on 2026-12-28. The table above says which launches need an OK. On the
same day Ethan approved adding `bun run types` and `bun run format` to the
commands that agents may run. A task needs a stated input domain, settled rulings and tests that
can fail. The first one is `Option` without `gen`, with its laws.

1. Write `~/.config/tarlatan/cringle.json` in the shape of `hodos.json`, with
   the `checks` block. Give `bun run check` and `bun run proofs` a command
   and a time limit each.
2. Ask Ethan to accept the Codex pin. Hodos uses 0.174.0. Use release v0.3.17,
   or v0.3.18 if it is out.
3. Copy the `tl-hodos` wrapper. Set `ELAN_HOME` so that Lean starts.
4. Put the state in `~/Desktop/projects/cringle-state` and the worktree in
   `~/Desktop/projects/cringle-wt/work`. Commit everything the task cites
   before `worktree create`, then copy `node_modules` into the worktree.
5. Probe the sandbox first. `research/laws/check.sh`, the skills test and the
   Lean compiler all need a temporary folder.
