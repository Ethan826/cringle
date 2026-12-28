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
   stops it. It needs a proof. Harm means that an effect runs twice, runs when
   it should not or is skipped, a resource is not released, an error disappears,
   or the program or its caller gets a wrong value or exit.
4. The claim borrows a published argument and changes its conditions. It needs a
   note that says why each condition still holds.
5. No source has it. It needs an adversarial review, a recorded fallback and
   Ethan's approval.

## Where each claim stands

Required layers come first. "None" marks a gap.

| Claim | Rules | Base | Middle | Top |
| --- | --- | --- | --- | --- |
| C1. After an exit, only cleanup runs. | 1, 2, 3, 5 | P1 to P4 | Yes, within bounds. Includes a `finally` entered by an exception. | **None** |
| C2. Each opened resource gets one release attempt, in the right order. | 1, 2, 3, 5 | P2, P8, and compiler tests that nobody else can make a step | Yes, within bounds. The invariants follow what each scope owes. | **None** |
| C3. Once the runner sees a cancellation, only cleanup runs. | 1, 2, 3 | P5, P7 | Yes, within bounds, with five ways for an abort to arrive | **None** |
| C4. No error disappears, except in a plain `finally` (rule 2 of the design). | 1, 2, 3 | P8 | Yes, within bounds | **None** |
| C5. An abort is told apart from another rejection. | 1, 2, 3 | P6, P8 | Part. Both kinds of abort rejection. Strange errors have tests only. | **None** |
| C6. Handling and recovery remove only what they cover, and a recovery gets an error of the type it expects. | 1, 2, 3 | [Compiler tests](../sketch/tracked/adversarial.types.ts) with cases that must fail | Yes, over [listed types](../sketch/tracked/search/README.md#types) | Part. Proved for requests in an older model. Nothing on recovery. |
| C7. A request gets the answer meant for it. | 1, 2, 3 | Compiler tests that a key is one literal | Part. The search over handler types checks inputs, answers and results for one request at a time. | Part, in an older model |
| C8. The monad laws hold. | 2, 3 | not required | **None**. Three example programs. | Proved for an older model |
| C9. Programs may nest 500 deep. | 1 | Tests on both runtimes | Exception | Exception |

C6 rests on TypeScript, and most of our later defects were there. Its premise is
that a value has the type TypeScript gives it. That is false after a cast, for
`any`, and for a number in a numeric enum. The library cannot repair it, so the
design says so. It also needs one key to mean one operation, which rule 10 of the
design provides.

Rule 4 has three notes, [below](#what-the-design-borrows). Koka's handlers still need
one. Rule 5 applies to
the closing protocol, to taking ownership inside the opening step, and to keeping
an error when an abort arrives. They have had four reviews and have no recorded
fallback.

## What the design borrows

We ran five JavaScript libraries, among them CAF, Effection and Effect, through the same
cancellation cases. The
[survey](../research/prior-art.md#cancellation-and-cleanup-without-fibers) has the
results. They do not fill a layer of the pyramid, because each layer tests or proves
something about Cringle's own code.

| Claim | Who already does it | What Cringle changes | Why the condition still holds |
| --- | --- | --- | --- |
| C2. A cancellation cannot come between an open and its release. | Effect. It defers a cancellation until the open has ended and the release is registered. | Cringle has no fibers, so it cannot defer a cancellation as Effect does. The step that opens a resource also registers its release. | The runner never drops a step that has started. The step registers the release as soon as the open succeeds, before any code of the program runs, and whether or not the caller has canceled. |
| C3. After a cancellation, only cleanup runs. | CAF, Effection and Effect. They stop a generator at a `yield`. | The runner first waits for the step that has started. | Only the runner can resume the generator. The step may succeed after the cancellation, so the runner checks the signal again before it resumes the body. |
| C4. A failed close does not hide the first error. | Java's suppressed exceptions, JavaScript's `SuppressedError`, and Effect | The exit has the first outcome and a list of the cleanup errors in order. It does not nest them. | The scope catches the error of each release, records it, and runs the next release. C4 does not cover an error thrown in a plain `finally`, where JavaScript itself drops the first error. |

The last column is an argument from reading the code. The searches test C2, C3 and C4
within the bounds of the searches, and nobody has proved the three claims.

**Waiting for Ethan's decision since 2026-12-28.** Should C2 move from rule 5 to rule 4?
Rule 5 is for a claim that no source supports. Effect already registers a release as
part of the open. C2 would still need its proof under rule 3. C1 stays under rule 5,
because we found no source for its closing protocol for generators.

**Waiting for Ethan's decision since 2026-12-28.** Should the Lean statements for C1 to
C5 have to rule out the outcomes below? Each one happened in another library. The design
has a [list](design.md#stage-2-what-to-state-and-prove) of outcomes that a statement
must rule out, and these would join it.

| Outcome | Claim |
| --- | --- |
| The caller's promise settles, and then the file opens and stays open. | C2 |
| The caller's promise settles before a close has ended. | C2 |
| A file closes while a step that has started is still running. | C2, C3 |
| The body starts its next step after a cancellation. | C3 |
| The error of a close replaces the error of the body, or of an earlier close. | C4 |
| Work fails for its own reason after a cancellation, and the exit does not contain the error. | C4, C5 |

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
5. **Ethan has approved none of the 44 statements.** He approved S1 to S6, which
   have no proofs and need new wording.

About a dozen of the theorems follow directly from the definitions. They are
useful checks of the definitions and should not count as evidence for the
library.

## What to do next

1. Extend the run search to values (C7) and to the monad laws (C8).
2. Write the statements for C1 to C5 in Lean, over a model with the same kinds
   of program as the search. The oracle is a draft of that model. Ethan approves
   the statements.
3. Prove them. Then prove that the closing protocol follows the model. The
   second proof is the harder one and matters more, since rule 3 is about what
   the library decides, and F1 was a mistake in that protocol.
4. Let Lean produce the expected results for the search's programs and compare
   them with the library. That ties the top layer to the code.
5. Write the note for Koka's handlers under rule 4, and the fallbacks for rule 5.

Until then the design may say that C1 to C4 were searched within bounds. It may
not say that they are proved.
