# Findings

Reviews of the sketch, newest first. Each finding stays here until a commit
fixes it or Ethan decides against a fix.

## 2026-12-30, found while drafting the layers

### F59. Blocks from two loaded copies of the library disagree. Open.

An outside review found this, and we reproduced both cases on fresh copies of the prototype on Bun and Node.

- Each copy numbers the errors that it catches with a counter of its own. A program has an inner cleanup from one
  copy and an outer one from another, and both throw. The exit lists the inner error first, as it should. After five
  other runs with the copy of the inner cleanup, the same program lists the outer error first. Rule 5 asks for the order in which they were caught. With one
  copy the order is right.
- Each copy has its own flag that says that a program is being closed. In a plain `finally` of such a program, a
  handler from the other copy ends the `finally` early.

The coordinator had written that other runs cannot change the order of two errors. That is true only if one counter
numbers both.

### F58. The check for a taken key can miss a duplicate, and can refuse a reloaded module. Fixed.

`operation` threw if its key was taken, as rule 10 of the [design](design.md) then said. Each loaded copy of the
library had its own set of taken keys. We ran two cases on Node and Bun:

- With a second copy of `handler.ts` loaded, both copies accepted `"shop/Price"`. A handler for the first
  operation then answered a request of the second, and nothing reported it.
- If the module that declares an operation ran again and the library did not, as with hot reload, `operation`
  threw, although nobody used the old operation any more.

The prototype has no such set now. A request names its operation, and a handler passes on a request of another
one, as rule 10 says since [decision 127](decisions.md). The first case then ends as a `Defect` that names the key, and the
second case works. The tests are in [operations.mjs](../sketch/tracked/operations.mjs), and the operations
[search](../sketch/tracked/search/README.md) has two operations with one key. The cost is that a second operation
with a taken key is no longer refused where it is declared.

## 2026-12-29, found by the reader of the fixes of F53 to F55

### F57. An error that a recovery throws anew can take the place of the same error on its way out. Fixed in the design.

In a cleanup, `catchTag` throws the error of an unreadable tag, and the error passes a plain
`finally`. That `finally` catches a second recovery, whose cleanup throws another error and whose
tag throws the same value as the first. The exit lists the other error first. Rule 5 of the
[design](design.md), as it stood then, asked for the first error first, since that error never
stopped being on its way. Since F49, a step that throws the same value has the same effect.

The fix of F54 caused this. Before that fix, the order here was right and the order in F54 was
wrong. The coordinator first wrote that no change of the library could give both orders. That was
false. The coordinator had compared only the signals that leave the whole cleanup, and the library
also sees each generator inside the cleanup end. If a generator that an error entered then
returns, that error is settled. A trial that follows this lists both orders right on Node and Bun,
at a cost in speed and in how deep programs may nest. It still fails if one generator body has the
first error in its `finally` and catches the second one itself. Nobody has found a reliable way
for that case.

Ethan decided on 2026-12-29 to change rule 5 ([decisions 108 and 110](decisions.md)). If the same error value
is thrown more than once in a run, its place in the list is not promised. The reader of the fix of F56 found
four more programs in which such an error has another place, or in which the first wording of the rule was
false. Two releases of one scope can disturb each other in this way too. With two different errors in place
of the repeated one, each of these programs lists them in the right order. We stopped repairing the order of
repeated errors there. A test in [tags.mjs](../sketch/tracked/tags.mjs) covers this case and the order of
different errors.

### F56. The error of a tag could still be listed too early in a closing `finally`. Fixed.

This is F54 in a second place. In the plain `finally` of a closing program, the library reports
the error of a tag at once, and the report did not say that the error was thrown anew. So the
error got the place of its earlier throw. The report says so now. Tests in
[oracle.test.mjs](../sketch/tracked/search/oracle.test.mjs) cover it, also for an error that is
still on its way out.

## 2026-12-29, found by the second reader of F51 and F52

The coordinator ran each program again, on Node and Bun. All three defects are older than the
fixes of F51 and F52. F54, F55 and the first case of F53 need a stop whose tag throws or changes
when it is read. No program of the search had such a stop, and now the search has two. Tests in
[tags.mjs](../sketch/tracked/tags.mjs) cover all three defects.

### F55. A `catch` can see the error of a tag that changes. Fixed.

A tag reads "Other" the first time and throws the second time. `catchTag` reads it twice: once to
select the stop and once to pass it on. The second error went into the program, where a `catch`
took it, and the run ended as `Done`. Rule 9 of the [design](design.md) says that such an error is
thrown after cleanup. By then the program has closed, so no `catch` in it can see the error.

The second read now happens outside the program, so its error is thrown after cleanup, like that
of the first read. If the second read matches the tag, the run ends with an error that says so,
and rule 9 has had this case since 2026-12-29. The first fix read the tag only once. An older test
refused that fix, since the program could then end with a failure that the type had removed.

### F54. The error of an unreadable tag can still be listed too early. Fixed.

This is what is left of F52. In a cleanup, a block throws an error and a `catch` takes it. Later
the tag of a stop throws the same error, after a cleanup that failed too. The exit listed the
error of the tag first, and rule 5, as it stood then, asked for it last. `recover` throws the
error itself, so it can know that the throw is new, as the runner does for a step since F49. The
last marker of `recover` now says so, and the runner forgets the old place. This fix left F56 and
caused F57.

### F53. A cancellation can hide an error while a recovery closes its program. Fixed.

The tag of a stop throws. While that program closes, a plain `finally` recovers from a second stop
whose tag throws too, and the caller cancels during a cleanup there. The exit was a `Defect` with
the second error, and it did not mention the first. Without the cancellation, the first one is the
defect and the second is listed. A marker had one place for the error around it, and here there
are two.

It also happened without such a tag. Two ordinary stops and a cancellation were enough to lose the
error that says that a closing `finally` ended early. The new search showed this on 2026-12-29,
when we put F53 back. That program has size 9 in the closing search, which goes up to 6. A test in
[closing.mjs](../sketch/tracked/closing.mjs) covers it.

The runner looked for a cancellation while the program was still closing. The Lean model does not. Now
the runner waits for the last marker of the closer, which has the error that is on its way out. So a
marker no longer needs the error around it, and that code is gone.

## 2026-12-28, found while checking the claims

An agent checked the wording of C1a, C1b and C4 against the prototype. The coordinator
ran each program again, on Node and Bun, except where the text says otherwise. F35,
F36 and F38 to F40 now have tests.

### F35. A cleanup error disappears inside a plain `finally`. Fixed.

The last marker of a block now says whether the block ended by itself. If it did, inside the
plain `finally` of a closing program, `close` lists the block's error and the early end.
`ensuring` runs its block under `drive`, as a handler does. Tests in
[closing.mjs](../sketch/tracked/closing.mjs) and a new [search](../sketch/tracked/search/README.md)
cover F35, F36, F38 and F40. Before the fix, the search found 4,676 wrong runs in 130,368.
The rest of this entry describes the code before the fix.

```ts
try {
  yield* fail("stop")
} finally {
  yield* ensuring(closeThatThrows)(succeed(1))
}
```

The exit is `Failure("stop")` with no cleanup error. A `scoped` in the same place loses the
error of its release too. Rules 2 and 5 of the [design](design.md) say that no such error is
lost, so the prototype broke them. `ensuring` and `scoped`
both use `guard`. When the body of `guard` succeeds, `guard` throws
`CleanupError` only after its last marker. `close` calls `return` at that marker, and the
throw never happens. The searches missed this error because their programs have no `ensuring`
or `scoped` inside a `finally`.

An error is also lost if a plain `finally` throws while the program closes inside an
`ensuring`: `ensuring(ok)(try { stop } finally { throw f })` exits as the failure, without
`f`. Without the outer `ensuring`, the exit lists `f`. The cause is the last marker of `ensuring`, as above.

### F36. A plain `finally` ends early without a report. Fixed: the exit now says so.

While a program closes, `finally { yield* ensuring(a)(ok); rest() }` runs `a` and then
stops. `rest` never runs, and the exit does not say so. The same happens after a `scoped`
or a recovery. `close` cannot use `next` after the last marker of such a block, because
the `finally` could end there and JavaScript would resume the caller (P1).

### F37. A jump out of `finally` resumes the program. Limit of JavaScript.

After a stop, `finally { break }` in a loop runs the code after the loop, and the exit is
still the stop. `finally { continue }` starts the loop again. Each later stop or request is
then refused and listed as a cleanup error, and an endless loop would never let the run
end. The checking agent also ran a `for...of` whose iterator throws while the loop
closes. A `catch` around the loop handles that error, and the program goes on. Like F8, no
runner can prevent any of this. Rule 1 of the design now lists
these jumps.

### F38. Cleanup errors can come out of order. Fixed.

The library now numbers each error when it catches it, and the exit lists them by number.
That is the order in rule 5 of the design. While an exception passes a plain `finally`, the
library has not caught it yet. An error that arises in that `finally` can then be listed first, although it was thrown second.

A scope opens A and then B, and stops. The release of B throws `first`. Then the release of A
runs a recovery around an `ensuring` whose cleanup throws `second`. The exit lists `second`
before `first`. An agent found this with the draft of the formal model, and the coordinator
ran it again on Node.

### F39. Rule 1 said too little about what goes on after a close. Fixed.

Rule 1 of the design said that an error from a plain `finally` is caught by a `catch` in the
same generator, and that only that generator goes on. Both were false. The agent that wrote the
formal model found two cases, and the coordinator ran both on Node and Bun.

- The `catch` can be in a generator that called the closing one. In the test, the `catch`
  was two callers up. The generator with the `catch` went on, and the generators between and
  above stayed closed.
- A handler's clause waits for a step when the run is canceled, and its `finally` throws. The
  program that asked could catch that error. Then that program went on, and so did its
  callers, up to the handler.

The first is a limit of JavaScript, and rule 1 now describes it. In the second,
the error reached the program through our own code. The clause of a handler now runs under
`drive`, which closes it. Its error is listed as a cleanup error, and the program that asked
stays closed. A test in [adversarial.mjs](../sketch/tracked/adversarial.mjs) covers a
cancellation and a stop.

### F42. The replacement of a recovery could let its caller go on. Fixed.

This is F39 in a third place. `catchTag` ran the replacement program with a plain `yield*`. If
the run was canceled while the replacement waited, and a plain `finally` in it threw, a `catch`
in the caller took the error and the caller went on. The replacement now runs under `drive`.
A test in [closing.mjs](../sketch/tracked/closing.mjs) covers each kind of block.

An independent reader found this. The coordinator had fixed the same mistake in handlers and
in `ensuring` and had not looked for other places. The [search](../sketch/tracked/search/README.md)
missed it for three reasons. The oracle had the same mistake, the invariants left out too many
events after a throw, and the smallest program that shows it had size 7. All three are corrected,
and the search now finds the defect at size 5.

### F52. The error of an unreadable tag was listed before the cleanup. Fixed.

Inside a cleanup, `catchTag` asks a stop for its tag, and reading the tag throws. Rule 9 of the
[design](design.md) says that this error is thrown after the stopped program has cleaned up. If that
cleanup failed too, its error should come first in the exit. The library numbered the error of the tag
when it read the tag, so that one came first.

We found this while we fixed F51. The comparison with the [Lean
model](../research/laws/tracked/README.md) got a program that throws the error of a tag twice, and one
difference was left after the fix of F51. The error now gets its number once the program has closed.
A test in [closing.mjs](../sketch/tracked/closing.mjs) and the comparison cover it.

### F51. A cleanup error could take the place of an error outside it. Fixed.

While a program closes, each marker that it sends also has the error on its way out around it. The
runner took that for an error that a block inside had caught. So if a release threw the same value,
the exit listed it too early. This needs a tag that throws when it is read,
and a release that throws the very same error, so it is rare. The defect is older than the fix of
F50, and the reader of that fix found it on Node and Bun.

The fix of F51 made a marker keep the two errors apart. Since the fix of F53, a marker has only
its own error. The search had missed this because none of its programs had a tag that throws, as
its page said. Two tests in [closing.mjs](../sketch/tracked/closing.mjs) and the
comparison with the model cover it.

### F50. A canceled loop went on if a handler's clause threw. Fixed.

A program asked in an endless loop and caught the error, and the clause that answered threw before
it took a step. The runner looked for an abort after a clause answered, and this clause never did.
On Node and Bun the loop went on for 100,000 rounds after the abort, where the test stopped it. The
second reader of the fix of F46 found this.

F46 fixed the loop whose clause answers. The coordinator tested that case and did not ask how
else a clause can end. Now a clause that throws is a checkpoint too ([decision
91](decisions.md)). If the run is canceled there, outside cleanup, no `catch` gets the error,
and the run ends with it as the `Defect`, as rule 9 of the [design](design.md) says. The abort
itself still ends the run as `Cancelled`. The first version of the fix, which Ethan had seen as
a trial, listed such an error too early inside a cleanup. A test in
[closing.mjs](../sketch/tracked/closing.mjs) now covers that.

[ending.mjs](../sketch/tracked/ending.mjs) and the wide and closing sets of the search have such a
clause now. The test and the wide set both fail with the older code. The model has the same
checkpoint, and so does claim C3. The comparison with the model had missed the defect as well, and
a new set of programs there finds it.

### F49. A step that threw an old error again got its old place. Fixed.

A cleanup catches the error of a block and goes on. Another error is listed, and then a step throws
the first error again. Rule 5 of the [design](design.md) lists it last, and the exit listed it first.
This came from the fix of F44, which remembers the place of an error that a block throws again. The
second reader found it, on Node and Bun.

The runner itself throws the error of a step into the program, so it knows that this throw is new. It
now forgets the old place. The search had missed this because each of its steps throws an error of
its own. A test in [closing.mjs](../sketch/tracked/closing.mjs) covers it.

### F44. A block inside cleanup could list its errors out of order. Fixed.

In `ensuring(ensuring(raise close)(raise body))(stop)`, the inner block catches `body` before
its own cleanup throws `close`. By rule 5 of the [design](design.md), the exit lists errors in
the order in which the library catches them, so `body` should come first. It listed `close`
first, because the outer block caught `body` again and gave it a new, later number. The runner
now keeps the first number. The agent that repaired the draft [Lean
model](../research/laws/tracked/README.md) found this when it compared the prototype with the
model.

The [search](../sketch/tracked/search/README.md) ran this program and accepted the wrong order,
because its oracle also gave the error a later number, and no invariant checked the order of errors.
We corrected the oracle and added an invariant before the fix. Both then found the defect in programs
of size 5. Three tests in [closing.mjs](../sketch/tracked/closing.mjs) cover it.

The runner recognizes an error by its value, and remembers the errors of one cleanup only until
that cleanup ends. One case is left. Code in a cleanup, or a clause that it asks, throws an
error that a block has thrown again before and that the cleanup has caught since. The library
cannot tell that from an error that passes through a plain `finally`, so the error keeps its first place. Since [decision 108](decisions.md), rule 5 promises no place for an error that is thrown twice. If a step throws the error anew, the place is right since F49, except
in the case of F57.

### F48. A canceled run may never end, although rule 8 said that every canceled run ends. Fixed in the design.

JavaScript lets a plain `finally` with a `continue` override the closing of a program (F37). So
`for (;;) { try { yield* step } finally { continue } }` goes on forever after a cancellation.
The same happens if a `finally` throws and a `catch` inside a loop takes the error. Rule 8 of
the [design](design.md) gave conditions for a canceled run to end, and these loops meet all of
them. The third attack on the draft Lean statements found this, and it happens on Node and Bun.

The coordinator had written that sentence of rule 8 on the same day and had tried only the two
exceptions that the sentence names, against [decision 78](decisions.md). Rule 8 now names this
case too, and the planned lint rule forbids such a `finally`.
[ending.mjs](../sketch/tracked/ending.mjs) runs 1,960 endless loops that meet the conditions,
and all of them end. An agent also found a way to end the loops that such a `finally` keeps
going: the runner gives up after a fixed number of attempts to close the program. That adds
about 100 lines, and the plain `finally` blocks around the program do not run. We put it off,
and the [backlog](backlog.md) has a row for it.

### F47. A handler's answer could end a closing finally. Fixed.

This came from the fix of F46. A program closes, and its plain `finally` runs a program with a
handler of its own. When the handler answered, the code that closes programs took the new
checkpoint for a stop in the `finally`. It then called `return`, and the rest of the `finally`
was skipped without a report. The agent that repaired the draft Lean statements found this when
it compared the prototype with the model. It happened on Node and Bun.

Nobody looks for an abort in a closing `finally`, so a handler there now skips the checkpoint.
The library itself calls `return`, and the `finally` runs before that call comes back, so the
library knows when a program is closing. The search had missed this because its programs for a
closing `finally` had no handler that only answers. They have one now, and the search finds the
defect at size 4.

### F46. A loop that only asks a pure handler could not be canceled. Fixed.

Rule 8 of the [design](design.md) said that a canceled run ends if every step and release ends and
the cleanup is finite. A program that asks for a price in an endless loop, with a handler that
answers from memory, takes no steps. So the runner never looked for the abort. On Node and Bun the
loop went on for 100,000 rounds after the abort, where the test stopped it.

Now each answer of a handler is a checkpoint ([decision 77](decisions.md)). The second attack on
the draft [Lean statements](../research/laws/tracked/README.md) found this. The search had
missed the defect because each of its handlers took a step or failed. The search now has a
handler that only answers, and it finds the defect in the older code at size 4. In one run on
GitHub on 2026-12-28, a request to a handler took 1.02 times as long as before on Node and 1.05
times on Bun. Those are the measured medians, and the timings cannot tell such small differences from
noise ([timings](../research/timings.md#a-planted-slowdown)).

### F45. The tag of a stop was read during cleanup. Fixed.

A cleanup stopped with an error whose `_tag` throws when it is read, as in
`catchTag("Stop", ...)(ensuring(bad)(raise body))`. The exit listed the error that the tag threw,
and the Lean model lists "Stop during cleanup". Ethan chose the model's answer
([decision 75](decisions.md)), since a stop in cleanup never selects a recovery. The library now
reports such a stop without reading its tag. A test in
[closing.mjs](../sketch/tracked/closing.mjs) counts the reads.

The agent that repaired the draft model found this. The search has no program with such a tag,
and the page of the search lists that gap.

### F43. Two copies of the library can list errors out of order. Limit.

Each copy of the library numbers errors by itself. If one run uses blocks from two installed
copies, the numbers do not fit together, and the exit can list the errors in the wrong order.

### F41. Rule 1 left out one case. Fixed in the design.

An exception is passing through a plain `finally`. The code in that `finally` stops, and a
second `finally` inside it leaves by `break`. The first `finally` then reaches its end, so the
exception goes on, and a `catch` in a calling generator takes it. That caller goes on. Rule 1 named
only an error that the closing `finally` throws. The agent that attacked the formal statements
found this, and the coordinator ran it again on Node and Bun. It is a limit of JavaScript.

### F40. The abort reason on its way out ends as a defect. Fixed.

A block throws the abort reason itself, and the abort arrives during its cleanup. Point 4 of
[decision 50](decisions.md) says that the exit is `Cancelled`. The prototype gave `Defect`. It
also gave `Defect` when plain code threw the reason with no block around it
([decision 59](decisions.md)).

## 2026-12-28, review of the fifth design draft

Ethan sent this review of commit `9f59915`. It recommends approval with two
changes. We reproduced both findings first.

| ID | What happened | Now |
| --- | --- | --- |
| F33 | A function that declared a unique symbol and made an operation from it gave two operations with one type and different keys. A handler for one removed the other from the type and did not answer it. | Keys are string literals. Since F58, a handler for one passes the request of the other outward, and the types still cannot tell them apart. |
| F34 | JavaScript could reach the constructor of a step through any step and make one that never registers its release. | The constructor needs a token that only the library has. |

The review suggested keeping symbols, with a rule and a lint check that operations
are declared once. String keys remove the cause. They cost something: a package
must choose keys that no other package uses, and loading one module twice in one
process throws.

## 2026-12-28, review of the fourth design draft

Ethan sent this review of commit `c6b5854`. It approves the architecture. We
reproduced each finding and wrote tests for it before the fix.

| ID | What happened | Now |
| --- | --- | --- |
| F25 | A number could enter the type of a numeric enum member, so `catchTag` removed a failure it did not handle. | Tags are string literals. |
| F26 | If reading an error's tag threw, the error left as a failure that the type had removed. | The read error is thrown, after cleanup. |
| F27 | An error typed without a tag could have one. `catchTag` then gave its callback a value of the wrong type. | `catchTag` needs a tag on every error. `catch` handles the rest. |
| F28 | An object shaped like a step could open a resource and never register its release. | Steps have a private field that only the library can set. |
| F29 | The invariants guessed from the program which steps were cleanup, and accepted broken runs. | Runs record it, and the invariants no longer see the program. |
| F30 | The invariants counted releases and did not check owner or order. | They follow what each scope owes, event by event. |
| F31 | Rule 8 said that a canceled program stops at once. JavaScript cannot do that. | Rule 8 lists the checkpoints. |
| F32 | A program that canceled its own run and then threw inside a recovery lost the error. We found this when F31 added such programs to the search. | Recovery closes only a program that is still open. |

The search over types also found that an enum member and a literal with the same
text counted as different tags. We had not seen this before. It is fixed.

## 2026-12-27, review of the third design draft

Ethan sent this review of commit `8149468`. We reproduced each finding, wrote
tests for it and then changed the prototype.

| ID | What happened | Now |
| --- | --- | --- |
| F19 | An open could be any program. If an abort came during its first step, the rest of its code ran, and a stop there replaced the cancellation. The oracle of the search had the same mistake and accepted it. | An open is one step. The search also checks invariants that use no oracle. |
| F20 | The library and the oracle disagreed about an open that contained another open and a recovery, at size 7. | Such programs no longer compile. Random programs now go beyond the exhaustive bounds. |
| F21 | An error whose `name` threw when read stopped the runner. The program was never closed, and nothing was released. | Reading an error cannot throw, and the runner closes any program that is still open. |
| F22 | A plain `finally` could make requests while an exception passed, though rule 2 said no. | The behavior stays, since JavaScript decides it. Rule 2 now says so. |
| F23 | A tag of a pattern type such as `` `Read:${string}` `` passed as a single tag. | The type must stand for exactly one value. |
| F24 | A function with a `_tag` counted as tagged in the types and not at run time. | Both accept it. |

F19 shows the limit of comparing with an oracle. One author read the rules, wrote
the library and wrote the oracle, and made the same mistake in both.

## 2026-12-27, exhaustive search

### F18. An error disappeared if an abort arrived during cleanup. Fixed.

A block threw or its cleanup failed, and the caller canceled while cleanup was
still running. The run ended as `Cancelled` and did not mention the error. The
[search](../sketch/tracked/search/README.md) found this in 3,018 of its first
32,320 runs. They all had this one cause. Now a cleanup error is listed beside
`Cancelled`, and an error that the block threw ends the run as the defect.

## 2026-12-27, review of the second design draft

Ethan sent this review. We wrote each case as a test, saw it fail on Bun and
Node, and then fixed the prototype. The tests are
[adversarial.mjs](../sketch/tracked/adversarial.mjs) and
[adversarial.types.ts](../sketch/tracked/adversarial.types.ts). The rules are in
the [design](design.md#rules).

| ID | What happened | Now |
| --- | --- | --- |
| F10 (B1) | `catchTag` with a tag of type `'A' \| 'B'` removed both failures and handled one. | The tag must be one literal. |
| F11 (B2) | An operation could be widened to `Operation<symbol, ...>`. Handling it then removed other operations from the type. | An operation's types are exact, and `handle` rejects a wide key. |
| F12 (B3) | A database opened inside a cursor's open closed before the cursor. | A release takes its place in the order when the open succeeds. |
| F13 (B4) | After a cancellation, an open could still start, a second wait could start, and an outer open could receive an inner resource. | A canceled program starts nothing new. |
| F14 (B5) | If building a release threw, the open resource had no release. | The release is built when it is due, and a throw is a failed release. |
| F15 | The recovery callback ran before cleanup. | It runs after cleanup. |
| F16 | Two operations could share one symbol and answer each other. | `operation` threw on the second. Since F58, each handler answers only its own operation. |
| F17 | If an error's own tag was a union, `catchTag` gave its callback a value of type `never`. We found this while testing F10. | The callback gets the error with the tag that matched. |

All of these had passed our tests before. The tests checked exits more often
than order, and used one wrapper or one open at a time.

## 2026-12-27, review of commit 1326302

Observed on Bun 1.5.0 and Node 26.6.0, with the same results on both.

### F1. A stopped program can keep running. Fixed.

A handler now refuses a request made in a plain `finally` during early exit
and reports an error. [closing.mjs](../sketch/do/closing.mjs) checks it on
both runtimes. This is what the review observed before the fix:

A helper stops, and its plain `finally` makes a request. If a handler answers
that request without waiting, the code after the helper runs.

```ts
const helper = P.gen(function* () {
  try {
    yield* R.fail('stop')
  } finally {
    yield* log('closing')
  }
})
const caller = P.gen(function* () {
  yield* helper
  write() // runs, although the helper stopped
})
```

The result is still `Failure('stop')`, so the caller of the program cannot see
that the write happened. `P.run` and `A.run` both do this, and so does a
canceled run.

The cause is the closing loop in `sketch/do/handler.ts`. It calls `next()`
after it answers a request made during closure. JavaScript then treats the
`yield*` in the caller as finished and resumes the caller. `A.ensuring` avoids
this with an end marker. The tests in `sketch/do/price.mjs` missed it because
no code followed the helper.

### F2 to F6. Exits that need a decision

| ID | Observed | Question |
| --- | --- | --- |
| F2 | An outer `catch` sees a throw through `scoped` unless a release also fails. It never sees one through `ensuring`, even if cleanup succeeds. It never sees a rejected wait. | When may a program catch a defect? |
| F3 | If a release fails after success, the root scope returns `CleanupFailed` with the value. An inner scope returns a defect without the value. | Should both report the same thing? |
| F4 | A typed failure in cleanup becomes the primary result after success, and a cleanup error after a stop. | May cleanup have typed failures? |
| F5 | A resource that a handler acquires closes with the scope that made the request. A shared connection can close too early. | Who chooses the scope? |
| F6 | `timers/promises`, `events.once` and `fs.readFile` reject with an `AbortError` whose cause is the reason. The runner reports a defect. | Does that count as cancellation? The [S5 revision](../research/laws/acquisition.md#review-before-proof) says yes and awaits approval. |

### F7. The outcome laws cannot detect F1

O1 through O6 say how results combine. F1 returns the right result and runs
the wrong code. We need a law about the order of events: after a stop, a
defect or a cancellation, no code of the body runs except its cleanup.

### F8. A plain `finally` that throws can restart its caller. Limit of JavaScript.

A helper stops and its plain `finally` throws. If a `catch` in the caller
handles that exception, the code after the `catch` runs. JavaScript resumes
the caller itself, so no runner can prevent it. The run still returns the
stop and does not mention the exception. Cleanup in `A.ensuring` does not have
this problem.

### F9. `pipe` ignores extra steps in JavaScript

The sketch's `pipe` takes at most three steps. The compiler rejects a fourth.
In a `.mjs` file nothing does, and the extra step is dropped without an error.
This hid a missing handler in a test. The `pipe` in `src` must refuse or
support any number of steps.

### F2 to F6 in the prototype

[sketch/tracked](../sketch/tracked/README.md) settles F2 to F6 as the
[design](design.md) proposes. The first sketch still behaves as described above.
