# Proposed Lean work

The [draft statements](tracked/README.md) for C0 to C5 are about the current design. Nothing
in them is proved. A second agent will try to break them, and then Ethan reads them. The rest of this
page is older.

Start with the [draft outcome laws](outcomes.md). They specify how
recovery affects cleanup errors. They await Ethan's approval.

Ethan approved the original [acquisition statements](acquisition.md).
Proofs remain on hold while we review scope lifetime and the proposed
revisions. The [guarantee catalog](../../docs/guarantees.md) separates
the existing synchronous proofs from the TypeScript experiments.

The questions below remain open. Effect's [scope tests](https://github.com/Effect-TS/effect/blob/main/packages/effect/test/Scope.test.ts)
exercise cleanup order. We found no published Lean proof there of the
acquisition statements.

## Next questions

- For [two branches](../../sketch/do/cancellation.mjs), can the parent
  settle before either child finishes its releases? Require that a child
  that observed cancellation never resumes the body. Host work outside
  the returned promise needs its own contract.
- Does regrouping binds preserve the sequence of requests and releases?
  Compare run-wide cleanup with lexical scopes. Moving a scope boundary
  can change when a file closes even if the return value stays the same.
- Can an explicit stack interpreter produce the same requests, answers
  and exits as the recursive model for every finite program? This would
  guide a stack-safe runner. Compare traces with TypeScript separately.
- For future schemas, does decoding an encoded value recover the value?
  If decoding accepts several spellings, re-encoding may normalize the
  input. Specify the normalization before promising equality.

Keep TypeScript variance and inference in compiler tests. A proof about
a Lean model of a constructor cannot certify TypeScript assignability.
