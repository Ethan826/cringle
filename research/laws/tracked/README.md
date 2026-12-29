# Draft statements about closing, cleanup and cancellation

**Only C2a is proved here, and Ethan has approved only that one.** Another theorem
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
| [Flight.lean](Flight.lean) | Where each error goes after its throw, for C1b, C4 and C5 |
| [Announce.lean](Announce.lean) | Programs with extra lines that say what comes next |
| [Ending.lean](Ending.lean) | When a run ends, for C1a |
| [Claims.lean](Claims.lean) | C1a, C1b, C2a and C2b |
| [ClaimsOfExits.lean](ClaimsOfExits.lean) | C3, C4 and C5 |
| [OwnsAtOnce.lean](OwnsAtOnce.lean) | The proof of C2a |
| [Meets.lean](Meets.lean) | Runs that the claims must accept |
| [MeetsMore.lean](MeetsMore.lean) | The same, after the first attack |
| [MeetsErrors.lean](MeetsErrors.lean) | The same, after the second attack |
| [Rejects.lean](Rejects.lean) | Runs that the claims must reject |
| [RejectsMore.lean](RejectsMore.lean) | The same, after the first attack |
| [RejectsErrors.lean](RejectsErrors.lean) | The same, after the second attack |

C0 says that the events of a run are the ones its program asks for. Most of the other claims look
only at the events. There are three exceptions:

- `Ends` in C1a is about finite programs and about loops that a cancellation can end.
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
There are 72 such mistakes, and one line that adds only a space, as a control. Ten of the lines
plant the same mistake in the machine and in the reader of C0. C0 cannot see those, and another
claim has to.

## Limits

- The searches are bounded. They cover programs with up to six parts,
  and random ones that are larger. They prove nothing.
- C0 cannot see a mistake that is in both the model and its reader. The other claims notice the ten
  that we planted, and may miss others. If a value were wrong in both, only a few cases would show.
- `Ends` leaves out a loop with a plain `finally` that jumps or throws, since it can run on after
  the close. It also leaves out a clause with a loop, since a cleanup may ask for it.
- The model does not cover the stack limit of rule 11 or the state of `handleWith`.
- On 2026-12-28 we compared the prototype with the model on eight bounded sets of programs, 93,763
  runs on Node, with values, errors and loops. They agreed on every run. The comparison leaves out
  failures of the runner.

A fresh agent attacks the statements a third time. Then Ethan reads them.
