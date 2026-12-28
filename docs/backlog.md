# Backlog

## Next

1. Decide how a program waits for a promise, and what cancellation does. The
   handlers in `sketch/do/handler.ts` are synchronous.
2. Decide how deep programs may nest. The limits measured so far are in
   `sketch/do/README.md`. `Option.gen` blocks overflowed earlier, at 3,000
   levels.
3. Decide whether a program may catch an exception that a handler's clause
   throws. Today its blocks close and the exception escapes.
4. Write a design for Ethan to approve.

## Settled by the price experiment

- A handler can remove one request from the type and add its own.
- `finally` runs when other handlers sit between the block and the stop.
  `sketch/effects.ts` and tinyeffect still lose it.
- `Result.succeed` widens with a leftover `Failure<never>` in the type.
  `Program.succeed` avoids it. Making `Result.succeed` precise is open.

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
