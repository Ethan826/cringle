# Backlog

The proposed [plan](plan.md) sets the order of work. If Ethan approves it, it
replaces the list under "Next". Start with F1 in the [findings](findings.md).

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
  If it makes a request, the caller can restart ([F1](findings.md)).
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

## Tarlatan enrollment

Not enrolled. On 2026-12-27 the Hodos, Heald and Tarlatan sessions each
advised waiting. A tarlatan task needs a stated input domain, settled rulings
and tests that can fail, and Cringle's design is still open.

Enroll when Ethan has approved a design and the first slice is one small pure
function with its laws. Then, each with Ethan's OK:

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
