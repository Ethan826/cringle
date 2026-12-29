# Draft statements about closing, cleanup and cancellation

**None of the claims here is proved, and Ethan has not approved them.** The one theorem written by
hand shows that an older wording of C3 is false. They are
candidates for the claims C1a to C5 in the [evidence page](../../../docs/evidence.md), about the
current [design](../../../docs/design.md). The proofs in the folder above are about an older model.

| File | What it has |
| --- | --- |
| [Program.lean](Program.lean) | The programs that the model can describe |
| [Machine.lean](Machine.lean), [Step.lean](Step.lean) | The state of a run, and what each step does to it |
| [Meaning.lean](Meaning.lean), [ClaimOfMeaning.lean](ClaimOfMeaning.lean) | C0: a run does what its program says |
| [Claims.lean](Claims.lean), [Ending.lean](Ending.lean) | C1a, C1b, C2a and C2b |
| [ClaimsOfExits.lean](ClaimsOfExits.lean) | C3, C4 and C5 |
| [Meets.lean](Meets.lean), [MeetsMore.lean](MeetsMore.lean) | Runs that the claims must accept |
| [Rejects.lean](Rejects.lean), [RejectsMore.lean](RejectsMore.lean) | Runs that the claims must reject |

C0 is new. The other claims are about the events of a run and do not mention the program. C0 says
that the events are the ones the program asks for.

```sh
sh research/laws/tracked/build.sh          # compiles everything
bun tools/lean-parts.mjs run searches      # looks for a run that breaks a claim
bun tools/lean-parts.mjs run mutants-0     # a quarter of the planted mistakes, 0 to 3
```

[lean.yml](../../../.github/workflows/lean.yml) compiles the files and
runs every search and all four quarters on each push. [searches.txt](searches.txt) lists the
searches. Each line of [mutants.txt](mutants.txt) changes the model or a claim, and names the
claims that must then be false for some run. The check fails if other claims are false, or fewer.
There are 56 such mistakes, and one line that adds only a space, as a control.

## Limits

- The searches are bounded. They cover programs with up to five parts,
  and random ones that are larger. They prove nothing.
- One agent wrote the model and C0. The searches cannot find a mistake that is in both.
- The search of `Ends`, the part of C1a about loops, tries only loop bodies that end in a step or
  an `ensuring`.
- The model does not cover the stack limit of rule 11 or the state of `handleWith`.
- In five bounded comparisons, the prototype and the model agreed on every run. They left out loops
  and failures of the runner.

A second agent attacks the statements next. Then Ethan reads them.
