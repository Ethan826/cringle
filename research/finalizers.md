# What the literature says about cleanup under handlers

Read on 2026-12-28, before stage 2. The coordinator read the sections on cleanup in three
papers, and not the whole papers. A second agent checked these notes against the same
sections and against the code.

- Leijen is Daan Leijen, [Algebraic Effect Handlers with Resources and Deep
  Finalization](https://www.microsoft.com/en-us/research/publication/algebraic-effect-handlers-resources-deep-finalization),
  2018, section 8.
- Voigt is Voigt, Schuster and Brachthäuser, [Dynamic Wind for Effect
  Handlers](https://doi.org/10.1145/3763155), 2025, sections 2.6, 2.7, 3.3, 3.4.4 and 6.
- OCaml is Sivaramakrishnan and others, [Retrofitting Effect Handlers onto
  OCaml](https://arxiv.org/abs/2104.00250), 2021, section 3.2 and related work.

## C1a and C1b. Closing a program

Leijen's `finalize` and our closing protocol have the same idea. A handler clause that does
not resume can call `finalize`. That resumes the program with a `cancel` expression, which
passes through each frame and runs the `finally` clause of each handler, from the inside
out.

| Leijen | Cringle | Where they differ |
| --- | --- | --- |
| The clause of a handler calls `finalize`, which unwinds the program up to that handler. | `drive`, a recovery or the runner calls `close`, which calls `return` on the generator. | `finalize` has a target handler and a result. `close` has neither, and may go on with `next` or `throw`. |
| A `finally` clause belongs to a handler, and does not run under it. | Cleanup belongs to `scoped`, `ensuring` or a plain `finally`. Releases run outside the body of their scope. | Our handlers have no cleanup of their own. |
| If a `cancel` leaves a clause that has neither resumed nor finalized, a `protect` frame finalizes the program. This is deep finalization. A clause that returns a value finalizes nothing. | When `drive` leaves, it closes the program if the program is still live. | An exception in one of our handlers is thrown into the program, which may catch it and go on. If the handler is being closed, the exception is a cleanup error, and the program stays closed. |
| `finalize` does nothing if its continuation has already been resumed. | `drive`, a recovery and the runner check `isLive` before they close. A close that is interrupted starts again, unless it had finished. | Leijen counts the uses of one continuation. `isLive` is about the whole generator, which may have been resumed for many requests. |

Theorem 4 says that every `finally` clause runs, if each operation clause has the form
`finalize(e)` and the evaluation ends. Such a clause may resume inside `e`. The paper
mentions a proof sketch, does not print it, and calls the formal proof work in progress.
It does not fully formalize the count of resumptions that `finalize` checks. Voigt says
that Leijen conjectures the theorem and does not prove it. The coordinator found no
machine-checked proof in two short web searches on 2026-12-28.

Section 8 has no counterpart for three parts of our protocol.

- JavaScript resumes the caller of `yield*` when a closing helper ends after `next` (P1).
  Our cleanup markers prevent that. They also shield cleanup from a cancellation and
  report errors.
- In the paper, a `finally` clause may start a second finalization. If the handler of the
  second one is under the handler of the first, the first finalization may end early. In
  Cringle, the remaining cleanup of `ensuring` and `scoped` still runs. Beside another exit, each error of that cleanup is listed, except in a case
  that the prototype got wrong at first ([F35](../docs/findings.md)). A throw in a plain
  `finally` can replace an earlier error, and a `catch` can handle the new one.
- The paper has no cancellation by a caller outside the program.

## C2b. One release attempt for each resource, in the right order

Voigt has a proved theorem about resources (3.6). For the theorem, the paper adds a table
to its machine that says whether each resource is open. In every step, each resource whose finalizer is on the
stack stays open, and every other one stays closed. Two choices of the paper fit our design. In
that machine, the open and the new frame are one step, as in rule 7. What the theorem states is an
invariant of single steps, so it also covers programs that never end.

The theorem does not give us C2b.

- It says nothing about the number of attempts, the order or a release that fails.
- The machine marks a resource as closed before the `suspend` clause runs. The paper has a
  program that throws before its `close`. If the handler does not resume, the file is
  never closed.
- When an operation passes the frame of a file, the `suspend` clause closes the file, and
  a `resume` clause may open it again. In Cringle the file stays open, because each
  request is answered at most once.

## C3. After a cancellation, only cleanup runs

None of the sections we read has a cancellation by a caller. OCaml ends a program early
with `discontinue`, which raises an exception where the program waits. It assumes that
each continuation is resumed exactly once. A second resumption raises an exception, but
nothing checks that a first one happens.

## Papers to read next

- Dolan and others, 2018, on effect handlers and asynchronous exceptions, which OCaml
  cites. The paper may have a source for C3.
- Schuster and others, 2022, on resource pools and exception handlers. Voigt says that it
  has a proof of resource safety. Its handlers do not resume, which is closer to closing.

## The plan for stage 2

Ethan approved two things on 2026-12-28. We prove our own version of theorem 4 and cite
Leijen, and C1 becomes C1a and C1b. The rest of this list is a proposal.

1. Start the model from Leijen's rules for `cancel` and `unwind`, where each request is
   answered at most once.
2. State C2b as an invariant of single steps, as Voigt does. Count the release attempts in
   place of a table that says open or closed, so that a failed release is visible.
3. In our version of theorem 4, the assumption about clauses should hold,
   because `drive`, a recovery and the runner each close a program that is still live. We
   have not proved that. That the run ends stays an assumption, since a step or a
   release may never end.
4. Put the exceptions for a plain `finally` into the statements of C1a and C1b. They are
   F8, F36 and F37 in the [findings](../docs/findings.md).

## Queries for C2b and C3

An agent ran these on 2026-12-28, and another checked the sources that they led to on 2026-12-29. The
[evidence page](../docs/evidence.md#what-the-design-borrows) says what we use. None of them was about
which scope owns a resource. The queries about other claims are left out.

| Query | What it found |
| --- | --- |
| Marlow Peyton Jones Moran Reppy "Asynchronous exceptions in Haskell" pdf block unblock bracket finally semantics proof | The paper |
| formal verification resource finalizers released exactly once reverse order acquisition even if finalizer fails bracket mechanized proof Coq Agda Isabelle | Nothing on C2b |
| verified semantics Java try-with-resources suppressed exceptions close reverse order formalization proof theorem | Java documentation, and no proof. Nobody opened arXiv 2409.20056 |
| formal semantics C++ destructors exceptions RAII Coq "object" construction destruction reverse order theorem Ramananandro "A Mechanized Semantics for C++ Object Construction and Destruction" | Theorem 16 |
| cats-effect Resource finalizers reverse order release error handling multiple finalizers fail suppressed composite exception laws | The documentation of cats-effect, ZIO and Effect |
| resource safety linear types exceptions finalizers destructors formal calculus theorem "each resource" destroyed exactly once affine ownership exceptions Munch-Maccagnoni | Congard and others |
| Ahman Bauer "Runners in Action" finalisation theorem exactly once finally exceptions signals Agda formalization Coop | The paper. No mechanization |
| Kiselyov Shan "Lightweight monadic regions" resources closed exactly once reverse order exception while closing handles safeClose multiple exceptions | The paper |
| formal semantics structured concurrency cancellation theorem "cancellation" finalizers uncancelable proof cats-effect Coq OR Agda OR Isabelle OR Lean mechanized | CQS (PLDI 2023), about synchronization. Nothing on C3 |
| cats-effect uncancelable MonadCancel laws "guarantee" "onCancel" cancelation finalizers error in finalizer dropped reportFailure documentation | `MonadCancel` |
