# Plan

**Approved by Ethan on 2026-12-27**, with every recommendation below. Stage 1 ended on
2026-12-28. Stages 2 and 3 now go claim by claim. Ethan reads a
[claim](../research/laws/tracked/README.md) once it has passed an attack, and its proof starts
after Ethan approves it ([decision 86](decisions.md)). C0, C0b, C1a, C1b, C1c, C1d, C1e, C2a, C2b, C3, C4
and C5 are proved.

Open research stops here. What remains is one design, written by answering
the nine questions below. After that, we build in small slices.

## Four stages

| Stage | Output | It ends when |
| --- | --- | --- |
| 1. Design | `docs/design.md`, with an answer to each question | Ethan approves the design |
| 2. Statements | Definitions and laws for how programs run and exit | A second agent has tried to break them and Ethan approves them |
| 3. Proofs | Lean proofs of the approved statements, and every other layer that the [evidence standard](evidence.md) requires | `bun run verify` passes and Ethan has reviewed the completed dossier |
| 4. Build | `src`, one slice at a time, tests first | Each slice passes `bun run verify` and an independent review |

`Option`, `Result` (both without `gen`), `pipe` and the type classes do not depend on how programs
exit. They can go from stage 1 to stage 4 while the proofs are under way. The
code that runs programs waits for stage 3.

## Questions the design must answer

| ID | Question | Recommendation |
| --- | --- | --- |
| Q1 | What is in version 1? | Data types, type classes, programs, handlers, scopes, cleanup and promises. Leave out pairs of programs, schemas and branching. |
| Q2 | May a plain `finally` make a request? ([F1](findings.md)) | Not during early exit. Report an error and offer `ensuring` for this. |
| Q3 | Do synchronous and async programs share one rule for cleanup? | Yes. One set of statements then covers both runners. |
| Q4 | When may a program catch a defect? (F2) | At any enclosing `catch`, with cleanup errors kept in the result. |
| Q5 | What happens if a release fails after success? (F3) | Stop the caller. Report it in the same way at every scope. |
| Q6 | May cleanup have typed failures? (F4) | No. The compiler rejects them. |
| Q7 | Who owns a resource that a handler acquires? (F5) | The handler chooses the scope. |
| Q8 | Which rejections count as cancellation? (F6) | The abort reason, or an `AbortError` whose cause is the reason. |
| Q9 | How deep may programs nest? | Set a tested minimum for version 1. Consider an explicit stack later. |

## The first law to prove

After a stop, a defect or a cancellation, no code of the body runs except its
cleanup. The statement must fail for the handler loop that has F1. The
[design](design.md#stage-2-what-to-state-and-prove) lists the four groups of
statements and the cases that each must rule out.

A Lean proof covers the model. For each law, tests must also compare the
model with the TypeScript code on generated programs. Those programs need
nested helpers with code after each `yield*`, because F1 hid there.

## Working rules

1. Each piece of work has one kind: a question, a proof or a slice. Say which
   before you start. A question ends in a recorded decision.
2. The sketch exists to answer questions Q1 through Q9. Add nothing else to
   it. Code in `src` never imports from it.
3. A new question enters the design only if its answer changes version 1.
   Otherwise it goes in the backlog under "Later".
4. Each claim says how we know it: proved in Lean, tested, observed once or
   assumed.
5. When someone finds a defect, record it in [findings](findings.md) and add a
   test that fails before the fix.
6. One agent writes to a checkout at a time. A second agent uses its own
   worktree and branch.
7. A different agent reviews each slice before it lands on `main`.

## Tarlatan

Stages 1 and 2 need Ethan's judgment and stay outside tarlatan. Ethan approved
the enrollment on 2026-12-28, with `Option` as the first task. The [backlog](backlog.md)
has the steps.

## Next

1. Done: fix F1 in the sketch, with a test that failed first.
2. Done: Ethan answered Q1 through Q9.
3. Done: a review of the second draft, with five blockers.
4. Done: a review of the third draft, with six findings.
5. Done: a review of the fourth draft. It approves the architecture.
6. Done: a review of the fifth draft. It recommends approval with two changes,
   which are made.
7. Done: Ethan approved the [design](design.md) and the
   [evidence standard](evidence.md).
8. Write the Lean statements for C1 to C5 and bring them to Ethan.
9. Enroll in tarlatan and draft the task for `Option` without `gen`.
