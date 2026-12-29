# Draft statements about closing, cleanup and cancellation

**C2a and C2b are proved here. Ethan has also approved C1b and C3 for a proof.** Another theorem
shows that an older wording of C3 is false. The claims are
candidates for the claims C1a to C5 in the [evidence page](../../../docs/evidence.md), about the
current [design](../../../docs/design.md). The proofs in the folder above are about an older model.

| File | What it has |
| --- | --- |
| [Program.lean](Program.lean) | The programs that the model can describe |
| [Machine.lean](Machine.lean) | The state of a run |
| [Step.lean](Step.lean) | What each step does to that state |
| [Meaning.lean](Meaning.lean) | What a program means, for C0 |
| [ClaimOfMeaning.lean](ClaimOfMeaning.lean) | C0: a run does what its program says |
| [Reading.lean](Reading.lean) | The reader of a trace. Before each event it knows what is under way and which blocks are open. |
| [Announce.lean](Announce.lean) | Programs with extra lines that say what comes next |
| [Ending.lean](Ending.lean) | When a run ends: a part of C1a, and C1d |
| [Claims.lean](Claims.lean) | C1a, C1b, C1c, C2a and C2b |
| [ClaimsOfExits.lean](ClaimsOfExits.lean) | C3, C4 and C5 |
| [OwnsAtOnce.lean](OwnsAtOnce.lean) | The proof of C2a |
| [ReaderMatches.lean](ReaderMatches.lean) | The proof that the reader and the machine agree at each moment, with four more files that start with `Reader` |
| [Ledger.lean](Ledger.lean), [Balance.lean](Balance.lean) | The proof of C2b |
| [Meets.lean](Meets.lean) | Runs that the claims must accept |
| [MeetsMore.lean](MeetsMore.lean) | The same, after the first attack |
| [MeetsErrors.lean](MeetsErrors.lean) | The same, after the second attack |
| [Rejects.lean](Rejects.lean) | Runs that the claims must reject |
| [RejectsMore.lean](RejectsMore.lean) | The same, after the first attack |
| [RejectsErrors.lean](RejectsErrors.lean) | The same, after the later attacks |

C0 says that the events of a run are the ones its program asks for. Most of the other claims look
only at the events. One reader (`follow` in [Reading.lean](Reading.lean)) goes through them once,
and a claim is a question about one event and the state before it. So read `Way`, `Layer` and `Now`
there first. There are three exceptions:

- `FiniteEnds` in C1a and all of C1d say when a run ends. C1d is about a program that loops and has
  no plain `finally` around or in the loop.
- C2b also counts the releases that are still on the machine's stack.
- Parts of C1a, C4 and C5 run a program with extra lines in it. The events alone cannot show that a
  cleanup did nothing, since that is the right run of a program with an empty cleanup.

```sh
sh research/laws/tracked/build.sh          # compiles everything
bun tools/lean-parts.mjs run searches      # looks for a run that breaks a claim
bun tools/lean-parts.mjs run comparison    # runs small programs on the prototype too
bun tools/lean-parts.mjs run mutants-0     # a quarter of the planted mistakes, 0 to 3
```

[lean.yml](../../../.github/workflows/lean.yml) compiles the files and
runs every search, the comparison and all four quarters on each push. [searches.txt](searches.txt)
lists the searches, and [comparisons.txt](compare/comparisons.txt) the comparisons. Each line of [mutants.txt](mutants.txt) changes the model or a claim, and names the
claims that must then be false for some run. The check fails if other claims are false, or fewer.
There are 75 such mistakes, and one line that adds only a space, as a control. Twelve of the
lines plant the same mistake in the machine and in the reader of C0, or in the programs that both
read. C0 cannot see those, and another claim has to. No claim sees the last line, a loop that stalls
(see Limits).

## Limits

- The searches are bounded. They cover programs with up to six parts,
  and random ones that are larger. They prove nothing.
- C0 cannot see a mistake that is in both the model and its reader. The other claims notice the twelve
  that we planted, and may miss others. If a value were wrong in both, only a few cases would show.
- A run may stop moving and break no claim, if its program loops and nobody cancels. C0 accepts the
  start of a run, `FiniteEnds` is about programs without a loop, and C1d needs a cancellation. So a
  server that hangs after eight events satisfies all of them.
- C1d leaves out four kinds of program that loop. Some of them end after a cancellation, and C1d
  does not say which.
  - One with a plain `finally` anywhere outside cleanup and clauses, even if that `finally` neither
    jumps nor throws. JavaScript can start such a loop again after the close (F37, F48).
  - One with a loop in a clause, since a cleanup may ask for it, and no cancellation reaches a
    cleanup.
  - One with a loop in a cleanup.
  - One with a round that meets no checkpoint.
- C1a sees the first line and the last line of each cleanup. If the middle were wrong in both the
  machine and the reader of C0, only a cleanup that throws or stops there would show it, in C4. Two
  cleanups in one program could also change places.
- A value that is wrong in both files does not show, for example the one that a `catch`, a clause or
  a recovery gets. C7 has to cover that.
- C3 accepts a look at any moment while code runs, although rule 8 allows it only at a checkpoint. A
  program with a step at that moment has the same trace. If the machine and the reader of C0 both
  looked right after a `catch` took an error, nothing would show it.
- C1c accepts a few harmless traces that no program has. The run starts twice, a cancellation is
  recorded twice, or code runs in the cleanup of a scope before its first release.
- The model does not cover the stack limit of rule 11 or the state of `handleWith`.
- On 2026-12-28 we compared the prototype with the model on eight bounded sets of programs, 93,763
  runs on Node, with values, errors and loops. They agreed on every run. The comparison leaves out
  failures of the runner.

Each claim has been attacked by several agents, and this is the simpler form that Ethan asked for
after the third attack ([decision 85](../../../docs/decisions.md)). After the fourth, C1c and C3 got
stricter. Ethan reads each claim by itself once it has passed.
