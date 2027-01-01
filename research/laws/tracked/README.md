# Draft statements about closing, cleanup and cancellation

**C0, C0b, C1a, C1b, C1c, C1d, C1e, C2a, C2b, C3, C4 and C5 are proved here.** Another theorem shows that
an older wording of C3 is false. The Lean statements are drafts of the claims C0 to C5 on the
[evidence page](../../../docs/evidence.md), about the current [design](../../../docs/design.md).
The proofs in the folder above are about an older model.

| File | What it has |
| --- | --- |
| [Program.lean](Program.lean) | The programs that the model can describe |
| [Machine.lean](Machine.lean) | The state of a run |
| [Step.lean](Step.lean) | What each step does to that state |
| [Meaning.lean](Meaning.lean) | What a program means, for C0 |
| [ClaimOfMeaning.lean](ClaimOfMeaning.lean) | C0: a run does what its program says |
| [ClaimOfWorld.lean](ClaimOfWorld.lean) | C0b: each step records the first cancellation, if the run is not over, the awaited answer, and a failure of the runner where a step of the host would start outside the library's cleanup. It records no other failure of the runner. |
| [Reading.lean](Reading.lean) | The reader of a trace. Before each event it knows what is under way and which blocks are open. |
| [Announce.lean](Announce.lean) | Programs with extra lines that say what comes next |
| [Ending.lean](Ending.lean) | C1d and C1e, about when a run ends |
| [Claims.lean](Claims.lean) | C1a, C1b, C1c, C2a and C2b |
| [ClaimsOfExits.lean](ClaimsOfExits.lean) | C3, C4 and C5 |
| [OwnsAtOnce.lean](OwnsAtOnce.lean) | The proof of C2a |
| [ReaderMatches.lean](ReaderMatches.lean) | The proof that the reader and the machine agree at each moment, with four more files that start with `Reader` |
| [Ledger.lean](Ledger.lean), [Balance.lean](Balance.lean) | The proof of C2b |
| [InsideOut.lean](InsideOut.lean) | The proof of C1a, with [Owing.lean](Owing.lean), [EndsInOrder.lean](EndsInOrder.lean) and two files that start with `Cleanup` |
| [ClosesQuietly.lean](ClosesQuietly.lean) | The proof of C1b, with [OpenCode.lean](OpenCode.lean) and [BlockNumbers.lean](BlockNumbers.lean) |
| [LooksInTime.lean](LooksInTime.lean) | The proof of C3, with [ChecksAhead.lean](ChecksAhead.lean) and [CaughtErrors.lean](CaughtErrors.lean) |
| [NoErrorIsLost.lean](NoErrorIsLost.lean) | The proof of C4, with three files that start with `Error` and two that start with `Stops` |
| [MakesSense.lean](MakesSense.lean) | The proof of C1c, with [NumbersUsed.lean](NumbersUsed.lean) |
| [ExitIsRight.lean](ExitIsRight.lean) | The proof of C5, with [RuleEvents.lean](RuleEvents.lean), [WaitingCode.lean](WaitingCode.lean) and [ValueReturned.lean](ValueReturned.lean) |
| [FiniteEnds.lean](FiniteEnds.lean) | The proof of C1e, with [Returns.lean](Returns.lean) and [Unwinds.lean](Unwinds.lean) |
| [CanceledEnds.lean](CanceledEnds.lean) | The proof of C1d, with [AfterCancel.lean](AfterCancel.lean) and [Regions.lean](Regions.lean) |
| [TellsWorld.lean](TellsWorld.lean) | The proof of C0b |
| [CzeroProved.lean](CzeroProved.lean) | The proof of C0, with 28 files that start with `Czero`. [CzeroPlan.lean](CzeroPlan.lean) derives C0 from one statement for each construct, for a run with no input, and for the whole run. [CzeroShape.lean](CzeroShape.lean) says how a page of the reader fits a state of the machine. |
| [Meets.lean](Meets.lean) | Runs that the claims must accept |
| [MeetsMore.lean](MeetsMore.lean) | The same, after the first attack |
| [MeetsErrors.lean](MeetsErrors.lean) | The same, after the second attack |
| [Rejects.lean](Rejects.lean) | Runs that the claims must reject |
| [RejectsMore.lean](RejectsMore.lean) | The same, after the first attack |
| [RejectsErrors.lean](RejectsErrors.lean) | The same, after the later attacks |

C0 says that the events of a run are the ones its program asks for. Most of the other claims are
about the events alone. One reader (`follow` in [Reading.lean](Reading.lean)) goes through them
once, and a claim is a question about one event and the state before it. So read `Way`, `Layer`
and `Now` there first. Four groups of claims need more than the events:

- C1d and C1e say when a run ends. C1d is about a program that loops and has no plain `finally`
  around or in the loop.
- C0b compares the events with what the caller, the host and the runner did.
- C2b also counts the releases that are still on the machine's stack.
- Parts of C1a, C4 and C5 are about a program with extra lines in it. The events alone cannot
  show that a cleanup did nothing, since that is the right run of a program with an empty
  cleanup.

```sh
sh research/laws/tracked/build.sh          # compiles everything
bun tools/lean-parts.mjs run searches      # looks for a run that breaks a claim
bun tools/lean-parts.mjs run comparison    # runs small programs on the prototype too
bun tools/lean-parts.mjs run mutants-0     # a quarter of the planted mistakes, 0 to 3
```

[lean.yml](../../../.github/workflows/lean.yml) compiles the files and runs every search, the
comparison and all four quarters on each push. [searches.txt](searches.txt) lists the searches,
and [comparisons.txt](compare/comparisons.txt) the comparisons. Each line of
[mutants.txt](mutants.txt) changes the model or a claim, and names the claims that must then be
false for some run. The check fails if other claims are false, or fewer. The list has 99 planted
mistakes, and one line that adds only a space, as a control. 15 of the lines plant the same
mistake in the machine and in the reader of C0, or in the programs that both read. For 14 of
these, C0 stays true, so another claim has to be false. For one line, a loop that stalls, no
claim is false (see Limits).

## Limits

- The searches are bounded. They cover programs with up to six parts,
  and random ones that are larger. They prove nothing.
- C0 stays true if the model and its reader have the same mistake. For each of the 14 such
  mistakes that we planted, another claim is false. An attack found eight more, and for six of
  them our searches found no false claim. In one, both files replace every program by one that
  does nothing. In others, a loop runs one round, or a request goes to the nearest handler of
  any key. For a seventh, the search reported a fault, but C1d does not cover that program. Most
  parts of C1a to C5 look only at the trace. Some look at the program, or at extra lines in it,
  and catch some of these mistakes. A person has to compare the reader with the design.
- Only C0b compares a trace with what the caller, the host and the runner did. If the
  machine recorded another answer and went on with it, or recorded a rejection as a value, every
  other claim would stay true. If it ignored a cancellation, only C0b and C1d would be false.
- A run may stop moving and break no claim, if its program loops and nobody cancels. C0 accepts
  the start of a run, C1e is about programs without a loop, and C1d needs a cancellation. So a
  server that hangs after eight events satisfies every claim.
- C1d leaves out four kinds of program that loop. Some of them end after a cancellation, and C1d
  does not say which.
  - One with a plain `finally` anywhere outside cleanup and clauses, even if that `finally` neither
    jumps nor throws. JavaScript can start such a loop again after the close (F37, F48).
  - One with a loop in a clause, since a cleanup may make the request that the clause answers,
    and no cancellation reaches a cleanup.
  - One with a loop in a cleanup.
  - One with a round that meets no checkpoint.
- C1a sees the first line and the last line of each cleanup. If the middle were wrong in both the
  machine and the reader of C0, only a cleanup that throws or stops there would show it, in C4. Two
  cleanups in one program could also change places.
- If a value is wrong in both the machine and the reader of C0, most claims stay true. An
  example is the value that a `catch`, a clause or a recovery gets. C7 has to cover that.
- C3 lets the runner look for a cancellation at any moment while code runs, although rule 8 lets
  it look only at a checkpoint. A program with a step at that moment has the same trace. If the
  machine and the reader of C0 both had the runner look as soon as a `catch` took an error,
  every claim would stay true.
- C1c accepts a few harmless traces that no program has. The run starts twice, a cancellation is
  recorded twice, or code runs in the cleanup of a scope before its first release.
- The model does not cover the stack limit of rule 11 or the state of `handleWith`.
- On 2026-12-31 we compared the prototype with the model on ten bounded sets of programs,
  113,127 runs on Node, with values, errors, and loops. They agreed on every run. In the tenth set,
  some requests have no handler, and some resources have no scope. The old model threw an exception
  there, which a `catch` or a plain `finally` of the program could see. An earlier and smaller
  form of that set had 4,412 runs in the old model, which takes more steps, and 577 of them differed.
  The other nine sets agreed. The comparison
  leaves out failures of the runner, and all but a few programs that throw one error value twice.
  In some of these the prototype and the model list the error in different places, which rule 5
  allows ([F44, F57](../../../docs/findings.md)).

Agents have attacked each claim. After the third attack, Ethan asked for a simpler form
of the claims, and these files have that form ([decision 85](../../../docs/decisions.md)). After
the fourth, C1c and C3 got stricter. Ethan reads each claim by itself once it has passed an
attack. C0b changed after its first attack. Ethan approved the new form before the second attack, which
found no run that breaks it and one more limit. In its present form
([decision 136](../../../docs/decisions.md)), C0b lets the trace record a failure of the runner only if
the runner failed. A request that nobody answers is recorded as an error from `unanswered`, outside
cleanup and unless the run was canceled first, and C0 checks it. The form of 2026-12-30 had no such
source, and it accepted a wrong machine that fails at the first step of the host and never starts it.
The last attack, on 2026-12-31, found no wrong machine that passes every claim and that no limit
mentions.
