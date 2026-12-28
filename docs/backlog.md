# Backlog

## Next

1. Build the price handler from the vision in TypeScript. Compare a constant
   price with a handler that requests HTTP. The Lean model proves the result
   for the model only.
2. Require `finally` to run when another handler sits between the failure and
   the code that stops it. `sketch/effects.ts` loses it today, and so does
   tinyeffect.
3. Decide how deep programs may nest. On 2026-12-27, with Node 26.6.0 and the
   default stack, nested `Option.gen` blocks worked at 1,000 levels and
   overflowed at 3,000. Nested `Program.gen` worked at 3,000 and overflowed at
   5,000. A chain of 10,000 `Program.map` calls overflowed.
4. Write a design for Ethan to approve.

## Questions for Ethan

- Is the text of the vision right? The handoff says nobody has confirmed it.
- Should Cringle try to improve tinyeffect first, as the study recommends?
- Which license? Hodos and Heald use MIT. This repository has none yet.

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
