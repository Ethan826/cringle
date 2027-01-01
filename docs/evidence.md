# Evidence

What a claim needs before anyone relies on it. This is the pyramid of proof that
Ethan approved for [durable-effect](https://github.com/Ethan826/durable-effect/issues/48)
on 2026-11-24. **A higher layer never replaces a lower one, and a claim needs
every layer whose rule applies to it.** Ethan approved the rules as
fitted to Cringle on 2026-12-28.

| Layer | In Cringle | Shows |
| --- | --- | --- |
| Top | A Lean proof, and tests that compare its model with the code | The claim holds for every input that the model can express |
| Middle | The [searches](../sketch/tracked/search/README.md). One compares runs with an oracle and checks invariants without it. One checks types against values. | No counterexample exists within the published bounds |
| Base | [Tests of premises](../sketch/tracked/premises.mjs), each with a control | JavaScript and the host behaved as stated in the cases run |

## Rules

1. The claim depends on JavaScript, the host or the TypeScript compiler. It
   needs a named premise and a test with a control that must differ.
2. The claim covers all programs, orders or moments of cancellation. It needs
   the search, with an oracle and with invariants that use neither the oracle
   nor the library. Agreement alone is not enough, as F19 showed.
3. The library decides something, and a mistake could do harm before anything
   stops that. The claim needs a proof. Harm means that an effect runs twice, runs when
   it should not or is skipped, a resource is not released, an error disappears,
   or the program or its caller gets a wrong value or exit.
4. The claim borrows a published argument and changes its conditions. It needs a
   note that says why each condition still holds.
5. No source supports the claim. Search first, and write down the date, the queries and
   the results. The claim then needs an adversarial review, a recorded fallback and
   Ethan's approval.
6. A sentence of the design says what cannot happen, or what always happens. Before you commit
   that sentence, write a program that tries to break it, and run the program on Node and Bun.

## Where each claim stands

Required layers come first. "None" marks a gap.

| Claim | Rules | Base | Middle | Top |
| --- | --- | --- | --- | --- |
| C0. In the Lean model, the trace of each run is one that a reader of the program accepts, or the start of one. The reader goes through the text of the program and finds every line, step, cleanup, release, error and result of the trace in it, in order. C0 believes the trace about what the caller and the host did, and C0b checks that. A mistake that the reader and the machine share does not show. Ethan approved this form on 2026-12-31 ([decision 138](decisions.md)). | 1, 2, 3, 5 | P1 to P8 | Part. The oracle compares each run with the program, and no invariant does. | [Proved](../research/laws/tracked/CzeroProved.lean) for the model on 2026-12-31 |
| C0b. A run starts with an empty trace. Each step of the machine records the first cancellation, if the run is not over, the answer that the runner waits for, and a failure of the runner where a step of the host would start outside the library's cleanup. No other failure of the runner is recorded. These records come first in the step, and a step of the host does not start if the runner fails there. Nothing recorded changes later. C0b does not check the error of a request that nobody answers or of a resource without a scope (rule 10). C0 does. Ethan approved this form on 2026-12-31 ([decision 136](decisions.md)). | 2, 3, 5 | not required | **None** for the prototype. The search of the Lean model checks this claim. | [Proved](../research/laws/tracked/TellsWorld.lean) for the model on 2026-12-31 |
| C1a. The cleanup of each block that the program had entered starts, from the inside out, and runs its own code from the first line to the last, unless an error or an exit ends it. Only a plain `finally` ends early. In a closing `finally`, no code runs after the first block of the library, and an error says so. After a recovery's program has closed, its replacement runs, an error is thrown or listed, or the runner sees a cancellation. | 1, 2, 3, 4 | P2 to P4 | Yes, within bounds. This includes a `finally` entered by an exception, and whole programs inside a `finally`. | [Proved](../research/laws/tracked/InsideOut.lean) for the model on 2026-12-29 |
| C1b. After a stop, a cancellation, a failure of the runner or an error, no code outside cleanup runs until a recovery takes the stop or a `catch` takes the error, unless JavaScript replaces the close ([F8, F37, F41](findings.md)). | 1, 2, 3, 5 | P1 to P4 | Yes, within bounds. The search leaves out the exceptions. | [Proved](../research/laws/tracked/ClosesQuietly.lean) for the model on 2026-12-28 |
| C1c. A trace makes sense. A step ends once, after it began. The trace records correctly whether a cleanup follows a return, an error or an exit. No number is used twice. A plain `finally` ends early if and only if an error or an exit left it. An error is caught while it is on its way. A recovery's program closes only for a stop that goes to that recovery. | 2, 3, 5 | not required | **None** for the prototype. The search of the Lean model checks this claim. | [Proved](../research/laws/tracked/MakesSense.lean) for the model on 2026-12-29 |
| C1d. A canceled loop ends if every step ends, each round meets a checkpoint, and all cleanup and every clause is finite. The program has no plain `finally` outside cleanup and clauses ([F48](findings.md)). | 1, 2, 3, 4 | P2 to P4 | Yes, within bounds | [Proved](../research/laws/tracked/CanceledEnds.lean) for the model on 2026-12-29 |
| C1e. If every step ends, a finite program ends. It was the last part of C1a until 2026-12-29 ([decision 96](decisions.md)). | 1, 2, 3, 4 | P2 to P4 | Yes, within bounds | [Proved](../research/laws/tracked/FiniteEnds.lean) for the model on 2026-12-29 |
| C2a. A cancellation cannot come between an open and its release. | 1, 2, 3, 4 | P2, P8, and compiler tests that nobody else can make a step | Yes, within bounds. The invariants follow what each scope owes. | [Proved](../research/laws/tracked/OwnsAtOnce.lean) for the model on 2026-12-28 |
| C2b. Each recorded resource, and each recorded cleanup from `addFinalizer`, belongs to the nearest scope that the code can see. Its release has started once or is still owed, and releases start newest first. When the scope has ended, it owes nothing. That the code of the release then runs from its first line to its last, unless an error or an exit ends it, is part of C1a. | 1, 2, 3, 4, 5 | The same as C2a | The same as C2a | [Proved](../research/laws/tracked/Balance.lean) for the model on 2026-12-28 |
| C3. Once the runner sees a cancellation, only cleanup runs, unless JavaScript replaces the close ([decision 50](decisions.md)). | 1, 2, 3, 4 | P5, P7 | Yes, within bounds, with five ways for an abort to arrive. The invariants leave out the exceptions. | [Proved](../research/laws/tracked/LooksInTime.lean) for the model on 2026-12-29 |
| C4. No error disappears, except in a plain `finally` (rule 2 of the design) or in a `catch`. The exit lists each cleanup error once, in the order in which the library caught them. If a block succeeded and its cleanup failed, `CleanupError` is thrown, unless the runner sees a cancellation first. `CleanupError` has the block's value and those errors, which the exit does not list again. A stop in cleanup is an error. | 1, 2, 3, 4, 5 | P8 | Yes, within bounds. If the same value is thrown twice, its place is not promised (rule 5, [F44, F57](findings.md)). | [Proved](../research/laws/tracked/NoErrorIsLost.lean) for the model on 2026-12-29 |
| C5. An abort is told apart from another rejection, and every exit has a cause in the run. A program that returned is `Done` with its value, also if it was canceled just before, unless an exit was closing the program already and JavaScript replaced the close. | 1, 2, 3 | P6, P8 | Part. Both kinds of abort rejection. Errors whose tag throws are in the tags search. Other errors that throw when they are read have tests only. | [Proved](../research/laws/tracked/ExitIsRight.lean) for the model on 2026-12-29 |
| C6. Handling and recovery remove only what they cover, and a recovery gets an error of the type it expects. | 1, 2, 3, 4 | [Compiler tests](../sketch/tracked/adversarial.types.ts) with cases that must fail | Yes, over [listed types](../sketch/tracked/search/README.md#types) | Part. Proved for requests in an older model. Nothing on recovery. |
| C7. A request gets the answer meant for it. | 1, 2, 3, 4 | Compiler tests that a key is one literal | Part. The operations search has two operations with one key, and a separate invariant checks which handler answers. The search over handler types checks the input, the answer and the result for one request at a time. | Part, in an older model. The current model tells operations apart by their key alone, so it cannot state rule 10. It also lets a `catch` take the error of a request that nobody answers, which rule 10 forbids outside cleanup. |
| C8. The monad laws hold. | 2, 3 | not required | Yes, [within bounds](../sketch/tracked/search/README.md#the-monad-laws), also for canceled runs | Proved for an older model |
| C9. Programs may nest 500 deep. | 1 | Tests on both runtimes | Exception | Exception |

C6 rests on TypeScript, and most of our later defects were there. Its premise is
that a value has the type TypeScript gives it. That is false after a cast, for
`any`, and for a number in a numeric enum. The library cannot repair it, so the
design says so. C6 also requires that no two operations have one key and the same types.
Rule 10 of the design asks programmers to see to that, and no tool checks it.

`Option`, `Result` and `pipe` have an exception to rule 3. Lean proves the monad laws for a model of the first
two, and tests alone support the rest ([decision 35](decisions.md)). No proof covers `pipe`. Its tests run every
number of steps from zero to nine, with a wrong step and a throwing step at every position. Ethan accepted them in place of a proof on
2026-12-31 ([decision 141](decisions.md)).

Rule 4 has six notes, [below](#what-the-design-borrows). C6 and C7 still need one, about Koka's
handlers. Rule 5 applies to three parts of the design: the markers that close a generator safely
(C1b), which scope owns a resource (C2b), and keeping an error when an abort arrives (C4). They
have had four reviews and have no recorded fallback. Rule 5 also applies to C0 and C0b, and neither has a recorded
fallback.

The [statements](../research/laws/tracked/README.md) for C0 to C5 exist in Lean. Of
these claims, C0, C0b, C1a, C1b, C1c, C1d, C1e, C2a, C2b, C3, C4 and C5 are proved. Nobody has searched
for a published source for C0 or C0b.

## What the design borrows

We ran five JavaScript libraries, among them CAF, Effection and Effect, through the same
cancellation cases. The
[survey](../research/prior-art.md#cancellation-and-cleanup-without-fibers) has the
results. They do not fill a layer of the pyramid, because each layer tests or proves
something about Cringle's own code.

| Claim | Who already does it | What Cringle changes | Why the condition still holds |
| --- | --- | --- | --- |
| C1a. An exit closes the program from the inside out. | [Leijen](../research/finalizers.md). A handler clause that does not resume can call `finalize`, which unwinds the program and runs each `finally` clause. | Each request is answered at most once. Cleanup may wait for the host. If one release or one `ensuring` cleanup fails, the others still run. | Leijen assumes that each handler clause finalizes and that the run ends. In Cringle, `drive`, a recovery and the runner each close a program that is still live. That the run ends stays an assumption. Leijen's paper does not prove the theorem, so we borrow only the design. |
| C2a. A cancellation cannot come between an open and its release. | Effect. It defers a cancellation until the open has ended and the release is registered. | Cringle has no fibers, so it cannot defer a cancellation as Effect does. The step that opens a resource also registers its release. | The runner never drops a step that has started. The step registers the release as soon as the open succeeds, before any code of the program runs, and whether or not the caller has canceled. |
| C2b, in part. When a scope has ended, each release has started once, newest first. | [Ramananandro, Dos Reis and Leroy, 2012](https://www.normalesup.org/~ramanana/research/cpp/2012popl.pdf), for C++ objects. Theorem 16: when a block ends, each part of its object was destroyed exactly once, in reverse order of construction. Corollary 7: nothing is destroyed twice. Both are proved in Coq. | The type of a C++ object fixes its parts. A Cringle scope records resources while the program runs. A release may fail, the caller may cancel, and cleanup may wait for the host. The paper has none of these. | The scope keeps its releases in the order of the opens and starts them from the newest. A release that fails has still started once. A resource that is opened during a release goes to the next scope outward, and without one nothing opens. The paper does not prove this for Cringle. Our Lean proof covers the model. |
| C2b, in part. If a release fails, the others still run. | [Java](https://docs.oracle.com/javase/specs/jls/se21/html/jls-14.html), section 14.20.3: "An exception from the closing of one resource does not prevent the closing of other resources." JavaScript's [`DisposeResources`](https://tc39.es/proposal-explicit-resource-management/) does the same for a list that grows while the program runs. | Building a release may fail too. The exit lists the errors in order and does not nest them. | The scope catches the error of each release, records it, and starts the next one. Java and JavaScript specify this, and we found no published proof of it. |
| C3. Once the runner sees a cancellation, only cleanup runs. | CAF, Effection and Effect. They stop a generator at a `yield`. The documentation of [cats-effect](https://github.com/typelevel/cats-effect/blob/series/3.x/kernel/shared/src/main/scala/cats/effect/kernel/MonadCancel.scala) has the rule that a cancellation, once observed, "must be respected, and it cannot be reversed". | The runner first waits for the step that has started. | During a run, no generator of the program moves unless the runner resumes the outermost one. The step may succeed after the cancellation, so the runner checks the signal again before it resumes the body. |
| C4, in part. A failed close does not hide the first error. | Java's suppressed exceptions, JavaScript's `SuppressedError`, and Effect | The exit has the first outcome and a list of the cleanup errors in order. It does not nest them. | The scope catches the error of each release, records it, and runs the next release. C4 does not cover an error thrown in a plain `finally`, where JavaScript itself drops the first error. |

The last column is an argument from reading the code. The searches test C1a, C2a, C2b, C3 and C4
within the bounds of the searches, and the table at the top says which have a proof for the Lean
model. Of these five, no proof yet: none.

Ethan split C2 on 2026-12-28 ([decision 43](decisions.md)). Effect already registers a release as
part of the open, so C2a falls under rule 4. We searched for a source for C2b on 2026-12-28 and
checked the results on 2026-12-29. Two parts of it now fall under rule 4, as the table says. The
third part, that a resource belongs to the nearest scope that the code can see, stays under rule
5, because nobody has searched for a source for it. Two cases of our comparison open more than one
file. In both, all six libraries, Cringle among them, tried to close each file once, the newest
first. Effection and CAF never closed a file that opened after the cancellation.

Ethan split C1 on the same day ([decision 44](decisions.md)). C1a follows Leijen's
design. C1b is about how JavaScript closes generators, and stays under rule 5 without a
fallback.

We searched the web twice for a source for C1, on 2026-12-28. The first query is about C1b
and the second about C1a.

| Query | What it found |
| --- | --- |
| JavaScript generator return() yield inside finally nested yield* delegation closing generator resumes caller async cleanup coroutine library | Descriptions of the language, and no protocol for closing |
| algebraic effects handlers finalizers one-shot continuation discontinue resource cleanup "finally" effects performed during unwinding semantics paper | Two papers about cleanup and effect handlers: [Leijen, 2018](https://www.microsoft.com/en-us/research/publication/algebraic-effect-handlers-resources-deep-finalization), with a design for finalizers, and [Voigt, Schuster and Brachthäuser, 2025](https://doi.org/10.1145/3763155), whose semantics respects resource bracketing according to its abstract. It also found [Retrofitting Effect Handlers onto OCaml](https://arxiv.org/abs/2104.00250), which assumes that each continuation is resumed exactly once, and the documentation of [Bluefin](https://hackage.haskell.org/package/bluefin-algae-0.1.0.0/docs/Bluefin-Algae.html), a Haskell library, on cleanup. |

We then read what the three papers say about cleanup. The [notes](../research/finalizers.md)
compare them with C1a, C1b, C2b and C3. None of them gives us C2b. We list the [queries of
the later search](../research/finalizers.md#queries-for-c2b-and-c3) in the notes. That search
also looked for the part of C4 that is under rule 5 and found nothing. Nobody has checked that
part of the search.

## The Lean proofs

They are sound for what they say. There are 44 theorems, none uses `sorry` or an
axiom of its own, and a planted axiom makes the check fail. The main ones are
real results: sequencing is associative, handling distributes over sequencing, a
request left after handling came from some clause (`request_origin`), and a
bound on effects stays a bound after handling (`within_handle`).

They do not yet hold up the design, for five reasons.

1. **They describe an older library.** The model has returns, absence, failures
   and requests. It has no cleanup, scope, throw, recovery or cancellation. C1
   to C5 cannot be stated in it.
2. **Nothing connects them to the current code.** The 320 comparisons run the
   first sketch, on three price handlers. None runs `sketch/tracked`.
3. **The part most likely to be wrong is outside the model.** Every serious
   defect was in closing generators, in ownership, in cancellation or in
   TypeScript's types. The model has none of them.
4. **Its handler answers every operation at once.** The library's handler
   answers one and passes on the rest.
5. **Ethan has approved none of the 44 statements.** The approved ones, S1 to S6,
   have no proofs and need new wording.

About a dozen of the theorems follow directly from the definitions. They are
useful checks of the definitions and should not count as evidence for the
library.

## What to do next

1. Extend the run search to values (C7).
2. Prove that the closing protocol follows the model. This proof is the harder one and matters more, since rule 3 is about what
   the library decides, and F1 was a mistake in that protocol.
3. Extend the [comparison](../research/laws/tracked/README.md) of the library with the Lean model. It covers
   ten bounded sets of programs now, and it ties the top layer to the code.
4. Write the note about Koka's handlers for C6 and C7. Search for a source for the part of C2b
   about ownership. Check the search for the part of C4 under rule 5. Write a fallback for each
   claim that stays under rule 5.

Until then the design may say that C1 to C4 were searched within bounds, except C1c, which no search of the prototype checks, and that a claim is
proved for the Lean model if the table says so. It may not say that the library is proved
correct.
