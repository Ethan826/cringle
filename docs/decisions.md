# Decisions

Ethan's decisions, newest last. Quotation marks show Ethan's exact words.

1. 2026-12-27. The name is Cringle, in its own folder with a vision. The
   record is entry 168 of the Hodos decisions.
2. 2026-12-27. The starting point is fp-ts with Effect-style higher-kinded
   types and generator `do`. Lean is for useful proofs. This comes from
   `docs/original-handoff.md`, which paraphrases Ethan.
3. 2026-12-27. "Bootstrap this repo and get it in git. Make sure to copy
   over skills, and let's contemplate tarlatan enrollment."
4. 2026-12-27. TypeScript 6.0.3 is a dev dependency. Ethan chose "Add it"
   when asked.
5. 2026-12-27. The rewritten `VISION.md` is the one to use. "You should use
   that now."
6. 2026-12-27. Cringle will not work on tinyeffect. "I disagree with updating
   tinyeffect." Cringle has its own interpreter. "That choice is not open."
7. 2026-12-27. The license is MIT. "MIT is."
8. 2026-12-27. "We will use HKTs from Effect". The reference is Effect's
   `TypeLambda` and `Kind`, with four slots. Hodos has a smaller version.
9. 2026-12-27. "Let's port Effect's HKTs with attribution and keep Cringle dependency-free."
   The library has no runtime dependencies. Ethan also approved a property
   testing tool. The sketch uses fast-check for development.
10. 2026-12-27. "I approve. Please write to docs." Ethan approved
    [S1 through S6 and their assumptions](../research/laws/acquisition.md)
    for the [guarantee catalog](guarantees.md). Cancellation waits for an
    outstanding acquisition to settle, even if that takes forever.
11. 2026-12-27. Remove `generated_images` from the repository and its history,
    and ignore it. "You may delete it from history, too. Make sure it's in
    the .gitignore."
12. 2026-12-27. The project needs more rigor. "We're sort of doing dev, sort
    of doing proofs, and sort of doing planning. I want to get some rigor
    into this now." The proposed [plan](plan.md) awaits approval.
13. 2026-12-27. Ethan approved the [plan](plan.md) and its recommendations for
    Q1 through Q9. "Yes."
14. 2026-12-27. Effect tracking is the main point of the design. "A principal
    design point was to do algebraic effect tracking." The design's first draft
    left it out. Ethan then approved adding it, with `IO`, recovery, handlers
    that change the result, `fn` with named generators, and a lint rule. "Yes."
15. 2026-12-27. Tagged values are built with constructors and tested with
    predicates that live beside the type. "What I see scrolling by is doing too
    much leaking for finished work." Ethan wants this in the
    readable-functional-code skill. We proposed it to the Skills session.
16. 2026-12-27. The effect-v4 rules guide Cringle. "Please bring in effect-v4
    rules at least in spirit since we're copying a lot of their stuff here."
    See [code style](code-style.md).
17. 2026-12-27. Established functional programming names come before Effect's.
    "I do want to stick with more 'hardcore' FP names than what Effect chose."
18. 2026-12-27. Prettier 3.10.3 is a dev dependency, with the settings of
    Hodos. "Yes to Prettier."
19. 2026-12-27. Ethan sent a review of the second draft. It keeps the
    architecture and the contents of version 1, and asks for a third draft that
    fixes five blockers. "I would keep the architecture and request a third
    draft before approving it."
20. 2026-12-27. Ethan asked for a full evaluation of the proofs against the
    pyramid of proof. "Please fully evaluate proofs and our pyramid of proof."
    The result is [evidence](evidence.md). Its rules for Cringle await approval.
21. 2026-12-27. Ethan sent a review of the third draft. "I would hold approval
    for another round." It asks to resolve F19 to F24 before the oracle becomes
    a Lean model.
22. 2026-12-28. Ethan sent a review of the fourth draft. "I would approve the
    architectural direction, including the single-step acquisition restriction.
    I would hold final approval of the design for one more focused revision."
23. 2026-12-28. Ethan sent a review of the fifth draft. It recommends that Ethan
    approve the draft with two changes and the evidence standard, and allow
    stage 2 and the first `Option` slice. Ethan has not yet said so.
24. 2026-12-28. Ethan approved the fifth draft of the [design](design.md) with
    both changes, including string keys. "Approve of the design."
25. 2026-12-28. Ethan approved everything that was asked: the
    [evidence standard](evidence.md), the start of stage 2, the setup of tarlatan
    for the `Option` slice with the Codex version that Hodos uses, and the push of
    the commits up to `7b3dc0b`. "Approve all, just checkpoint." Each tarlatan
    launch still needs its own OK.
26. 2026-12-28. The vision now says that an operation has a string key.
    Sequencing keeps the name `flatMap`. "Yes, yes, yes."
27. 2026-12-28. The first `Option` slice has `none`, `some`, `isNone`, `isSome`,
    `match`, `map`, `flatMap` and `fromNullishOr`. "Approved." `yield*` and the
    instances wait. "Approved if that fits the design and planned proofs." They
    fit: the design builds the type classes third and programs after the proofs.
28. 2026-12-28. Ethan approved one launch of the sandbox probe in the new
    worktree. "Yes."
29. 2026-12-28. For the `Option` slice, `match`, `map` and `flatMap` may be
    overloaded `function` declarations. The slice cites Lean's proof of the monad
    laws, with no direct comparison to Lean. Ethan also approved a local commit
    and a Codex review of the task. "Please do those things, but also let's get
    to the Codex task review."
30. 2026-12-28. Ethan gave standing permission for a full tarlatan session under
    the rules of Hodos and Heald. The [backlog](backlog.md#delegation) lists them.
31. 2026-12-28. Ethan approved a third correction round for the `Option` session.
    Further unusual ways to write a tag go to the backlog. "Approved."
32. 2026-12-28. Ethan approved closing the `Option` session as finished, a local
    commit and one push. Ethan also asked for the draft of the next task. "Yes.
    Then push and do the next task draft."
33. 2026-12-28. Ethan approved the [`Result` task](tasks/2026-12-28-result.md): its
    nine functions, exact error types, overloaded `function` declarations for five
    of them, and the evidence exception that `Option` has. Its session runs under
    the same standing rules. "Yes, though what would it look like to improve 4?"
    The fourth item was the evidence exception.
34. 2026-12-28. A direct comparison of `Option` and `Result` with Lean is the next
    task after `Result`. "Yes".
35. 2026-12-28. For both `Option` and `Result`, tests alone support the claims that
    Lean's proof of the monad laws does not cover. Both task pages list them.
    "Approve your other recommendations".
36. 2026-12-28. The `Option` functions should accept a union of options. That fix
    comes before the comparison with Lean. Agents may run
    `bun run proofs --compare`, and `tl check` runs it in place of
    `bun run proofs`, once the `Result` session is closed. "Yes."
37. 2026-12-28. Update to Skills v7.0.0, with the rules block in `AGENTS.md`, in a
    commit of its own after `Result` lands. "Yes to skills."
38. 2026-12-28. A saved step made from a generic function, such as
    `flatMap(succeed)`, may give the value type `unknown` when it is called later.
    Ethan accepted that limit for `Result`. Ethan also approved closing the `Result`
    session as finished, its local commit, and one push after the Skills commit. These steps start
    in a new session. "Yes to all your questions once we reset."
39. 2026-12-28. A Claude Code hook in this project asks for a retrospective before
    each `git commit`. "Yes to all 3."
40. 2026-12-28. The hook stays as it is, also for the Claude agents that tarlatan
    starts. The coordinator tries `bun run check` in the sandbox before the next session.
    Before each push that includes code, a fresh agent reads the work, as the
    retrospective skill describes under "The second reader." "Yes."
41. 2026-12-28. The hook also asks who reviewed new prose. The next task splits
    `test/option.test.mjs` and `tools/gates.test.mjs` and adds a gate for the limit of
    250 lines. "Yes."
42. 2026-12-28. Rule 5 asks for a recorded search first. The statements of stage 2 must
    also rule out the bad outcomes that we saw in other libraries. The same answer moved
    all of C2 to rule 4, which decision 43 replaces. "Yes."
43. 2026-12-28. C2 becomes two claims. C2a, about a cancellation between an open and its
    release, moves to rule 4. C2b, about one release attempt in the right order, stays
    under rule 5. The coordinator reads two papers on finalizers before anyone writes a
    Lean statement. One push of `main` follows if a fresh agent finds no false statement
    in the corrected pages. It has commits `6f2b865` and `57e59c6` and the correction.
    "Yes to all, including push."
44. 2026-12-28. We prove the version of Leijen's theorem that Cringle needs, and leave
    the original alone. C1 becomes two claims. C1a, about closing a program from the
    inside out, falls under rule 4. C1b, about JavaScript's generators, stays under rule
    5. The statements of stage 2 come before the task about unions of options. A fresh
    agent checks the notes on finalizers, and the coordinator then commits them locally.
    "Yes."
45. 2026-12-28. Agents prepare the next tasks outside tarlatan, in two waves. The patch
    that splits the long test files, adds the gate for 250 lines and starts fewer
    processes lands as an ordinary commit, after a fresh agent has reviewed it and Ethan
    has approved the commit. The rule that kept formal work on Astra is gone. "Approved
    as to all."
46. 2026-12-28. We fix F35 with a test that fails first, make F36 report an error, and
    add both shapes to the search. This waits for the draft of the formal model. Rule 1
    of the design also names `break` and `continue` in a `finally` (F37), and a lint
    rule against them is planned. After the session on unions of options, the
    coordinator sends the Skills session a proposal about work before a session,
    whichever way the numbers come out. "Approved as recommended."
47. 2026-12-28. Cringle adopts the decision-core architecture as Hodos does, with a gate
    for the imports between layers. The coordinator drafts a page with the layers as a
    change to the design, for Ethan to approve. The next session also fixes the types of
    `Result` for nested calls and for saved steps in a pipe, if types that work are
    found. "I agree with both."
48. 2026-12-28. If our closing protocol solves a problem of Effection, we give its
    authors something that they can run: a pull request, or a folder in Ethan's
    repository `issue-repros`. "Our work product, if we can solve Effection's problems,
    should either be a PR or something in the repro repo."
49. 2026-12-28. The session on unions of options may change how the functions read their
    arguments, so that a call such as `reduce(O.map, start)` is refused or fails with a
    clear error. The new types of `Result` ship only together with that. The gate for
    250 lines may skip `sketch` for a time, and not for good. "Approve all as long as 3
    isn't permanent."
50. 2026-12-28. Six points about closing a program. (1) Rule 8 and C3 have the same
    exception as C1b. (2) Cleanup errors come in the order in which they were thrown.
    (3) A failure that happened before a cancellation stays the exit, unless a recovery
    would have gone on. Then the exit is `Cancelled`. (4) If a block throws the abort
    reason itself on its way out, the exit is `Cancelled`. (5) In a plain `finally` of a
    closing program, code after the first `ensuring`, `scoped` or recovery does not run,
    and the exit lists an error. (6) The design describes `return` in a `finally`, and a
    cancellation before the run starts.
    The same answer starts the second wave of agents, adds a link to `lean-toolchain` at
    the root, and asks for one prose review before the next push. "Approve as
    recommended as to all."
51. 2026-12-28. The coordinator may commit the open pages and the link `lean-toolchain`
    locally, after a full `bun run verify`. "Yes."
52. 2026-12-28. Each function of `Option` and `Result` that has two call styles checks its
    subject. A subject that is neither case of its type throws a `TypeError`. The types
    refuse such a call already, unless something like `any` hides it. This goes into the
    draft of task 2. "Yes, though can we also catch that at the type level?"
53. 2026-12-28. Task 2 also gets three small fixes. The value and error types are read from
    the fields of a value, so that a hand-written tagged object gets no false type. The
    type names that a user needs for a helper of their own are exported. `none` takes a
    type argument. "1 yes".
54. 2026-12-28. Functions with a callback have one call style: they take the callback alone
    and return a function that takes the subject. The direct style, such as
    `O.map(option, change)`, goes away. "I prefer unary-only curried functions." This
    replaces the two call styles of decisions 29 and 33. The check of the subject in
    decision 52 stays.
55. 2026-12-28. Two error classes with the same shape become one inside a `Result`, so each
    needs its own `_tag`. The documentation says so prominently. The prior art for a
    helper is Effect's tagged error. "Use Effect's tagged error as prior art."
56. 2026-12-28. `as any` is allowed only in a very small scope, where nothing else works,
    and with a proof by logic or by tests that it is sound. "In extremely limited scopes,
    if there is ABSOLUTELY NO WAY AROUND IT, we can use `as any` if we also prove
    soundness through logic or tests."
57. 2026-12-28. Seven points. (1) `fail` and `mapError` make lists that fit `string[]`, and
    give up `readonly`. (2) The library ships `TaggedError`, in a small task after task 2.
    (3) Task 2 ships `pipe`, as a function. The coordinator compares the types and the
    implementations of Effect and fp-ts, and takes the most efficient one with the best
    types. (4) `map` and the similar functions throw if their callback is not a function.
    (5) The coordinator tries to stop a program from going on after a handler's clause throws
    during a cancellation (F39), with a test that fails first. (6) Rule 1 of the design says
    that a `catch` in a calling generator can take the error of a closing `finally`.
    (7) Rule 2 says to put `ensuring` around the block, and not in a `finally`. "Yes to all."
58. 2026-12-28. `pipe` takes at most nine steps. The README of the prototype names every open
    difference from the design, and `AGENTS.md` asks for a search of all pages when a rule or a
    finding changes. The coordinator may commit these pages and the fix of F39 locally, after
    a full verify. "Yes to all."
59. 2026-12-28. Five points. (1) An agent repairs the Lean statements, and a fresh agent attacks
    them again, for about 500,000 to 700,000 tokens more. (2) If plain code throws the abort
    reason itself after the abort, the exit is `Cancelled`, with or without a block around it.
    (3) Rule 1 of the design names the case in F41. (4) The evidence page gets the exceptions of
    C1b and C3 together with the repaired claims. (5) A sentence of the design that says what
    cannot happen needs a program that tries to break it, on Node and Bun, before its commit. A
    failing test is run and its message read before the fix, in a separate command.
    "Approved as recommended."
60. 2026-12-28. The exit lists cleanup errors in the order in which the library catches them.
    This replaces point 2 of decision 50, and C4 changes with it. The coordinator may commit
    the fixes of F35, F36, F38 and F40 locally, with the new search. "Yes to all."
61. 2026-12-28. Version 1 exports `Functor`, `Applicative` and `Monad`. It has a `traverse` for
    lists of options and of results that stops at the first failure, and `validateAll`, which
    collects every error. A generic `Traversable` may come later. `Comonad`, `Extend` and
    `Monoid` stay out. Hodos and Cringle keep separate copies of what they share, and we
    compare them once version 1 and the zipper of Hodos have settled. "Yes."
62. 2026-12-28. The first npm version is `0.1.0-alpha.1`, with `Option`, `Result` and `pipe`,
    right after task 2. There is no empty placeholder, since the
    [policy of npm](https://docs.npmjs.com/policies/disputes) forbids publishing a package
    only to reserve its name. `"private": true` stays in `package.json` until then. The
    coordinator prepares the next push with the prose review and the second reader, and
    then asks for the push. "Yes".
63. 2026-12-28. The prose review before this push covers the pages that people read, and leaves
    out `HANDOFF.md` and this page. It has at most two rounds. A second reader checks the
    code and the oracle of the search. The estimate is 315,000 to 450,000 tokens. "Yes".
64. 2026-12-28. Cringle is made of small modules with one job each. Each can be imported without
    the rest, and none imports Hodos. Later, Hodos may build parts of Cringle into its own
    package, in a release of its own after its zippers, if neither library gets worse by it.
    Where a need of Hodos would bend Cringle, Hodos keeps its own version. The copies of
    decision 61 are therefore for now. "Yes to both."
65. 2026-12-28. `fromOption` makes errors as `fail` and `mapError` do (57): a list in an error
    fits `string[]`, and nothing in it is readonly in the type. "Yes to both."
66. 2026-12-28. Three points. (1) The coordinator may commit the fix of F42 locally, with the
    corrected checks, once the full verify passes. (2) If a change makes a check accept more,
    the coordinator says so in the request to Ethan, with the number of runs that it silences,
    an example and the reason. (3) After the push, the coordinator looks into `fn` and the cost
    of generators in loops. The new wording of rules 1 and 2 is still open. "Approved, except
    what are we saying about the finally? How does this impact practical code?"
67. 2026-12-28. The new wording of rules 1 and 2 of the design is approved. For users, one
    sentence comes first: in a plain `finally`, do only cleanup that finishes at once, and put
    the rest in `ensuring` or `scoped`. The planned lint rule forbids `yield*`, `throw`,
    `return`, `break` and `continue` in a `finally` of a program. "Agree to all except let's
    reset sooner."
68. 2026-12-28. Performance is measured in GitHub Actions, and not on the Mac. "Also the
    'measure on a quiet machine' stuff should all get pushed to GitHub CI." The coordinator
    proposed two workflows: timings that are started by hand, with the old and the new version in
    one job, and the slow searches on each push. A push of a workflow still needs an OK.
69. 2026-12-28. The CI work of decision 68 becomes one local commit. The prose review and a second
    reader come before the push, which still needs Ethan's OK. `AGENTS.md` gets a line about timing
    comparisons: run each case once, and measure the planted slowdown on its own. "Approved."
70. 2026-12-28. The commit of decision 69 also has wording fixes from the prose review, and one of
    them is in rule 9 of the design. `main` is pushed after it. The rules about CI branches stay
    off, and `actionlint` waits. `AGENTS.md` gets a line about running the steps of a workflow
    locally. "Approved."
71. 2026-12-28. The Lean checks run in GitHub Actions, and drafts of statements may be public
    before Ethan has read them. Each draft says that it is not proved and not approved. "I don't
    mind drafts being public. We ledger them anyway right?"
72. 2026-12-28. The README gets a section on running once around a loop, a table of what exists,
    and a test that runs its examples. `AGENTS.md` asks for an update of the README when a stage or
    a part changes state. One round of prose review comes before the commit. "Also the README is
    out of date." "Yes." The README also compares Cringle with other libraries. "Let's say what
    we're doing vs Effect, FP-Ts, etc. also our proof standards, modularity, etc."
73. 2026-12-28. After a second round of prose review on the README, one commit has the README, the
    Lean workflow, the draft statements and the findings F44 and F45. Then `main` is pushed, which
    makes the draft statements public. "Yes."
74. 2026-12-28. The coordinator asked for the push of decision 73 without saying that no second
    reader had read the code, and that only the README had a prose review. Both reviews now come
    first. `AGENTS.md` gets a line about what a request to push lists. If nothing serious stands
    after the reviews, the coordinator commits and pushes `main`. "Okay let's do that."
75. 2026-12-28. If a cleanup stops, the exit lists "Stop during cleanup", and the library never reads
    the tag of that stop (F45). "Yes." The coordinator may commit the fix of F44 locally, with its
    tests, the changes of the search and the pages. "Yes."
76. 2026-12-28. Before the coordinator asks Ethan to give up a guarantee or a feature, it tries to
    keep it, and says what it tried. For public types and behavior, a fresh agent tries first, for
    an estimated 50,000 to 150,000 tokens. `AGENTS.md` gets the rule, and the Skills session hears
    about it. The coordinator may commit this and the fix of F45 locally. "It is a little strange
    that we sometimes wind up with, 'Can I relax [guarantee or feature]' and I say, 'Can we not'
    and then you do a little more thinking and say, 'Good news!'" "Yes, and also tell Skills".
77. 2026-12-28. Four points. (1) Each answer of a handler is a checkpoint (F46, rule 8). Its cost is
    measured in GitHub Actions before the next release. (2) Rule 2 says that an exception is lost if
    a plain `finally` stops. (3) Rule 4 says that a `catch` in a cleanup sees a stop as an error.
    (4) One agent repairs the Lean statements and gives the searches values, and then a fresh agent
    attacks them a third time, for an estimated 500,000 to 650,000 tokens. "Approved".
78. 2026-12-28. Point 5 of decision 59 also covers a sentence of the design that says what always
    happens. It needs a program that tries to break it, on Node and Bun, before its commit. Rule 8
    said that a canceled run always ends, and nobody had tried to break that (F46). "Yes to your
    rule".
79. 2026-12-28. Five points. (1) The design gets the rule that code in a program is pure, except
    for state of its own, and our examples are checked against it. (2) The backlog gets an
    environment that is declared and answered with `provide`, operations such as `Clock` and
    `Random`, and a test helper that runs a program twice. (3) Synchronous and async work stay
    separate entries. (4) Labels for the sources of `IO` and `Async` need research, a design and
    proofs before anyone builds them, and a label is not a global string. (5) Once the present Lean
    statements are settled, the coordinator drafts one that says that a run performs only the
    effects in its list, if the code follows the rule of point 1. "This requires research methinks,
    or at least competent design and proofs. I agree with what your saying. Prior art on IO lables
    would be nice. And not global strings, right?"
80. 2026-12-28. Each entry of the [prior-art page](../research/prior-art.md) says what Cringle does
    about it: adopted, rejected with the reason, or open with a row in the backlog. The page gets
    this together with the research on labels. "Yes."
81. 2026-12-28. Four points, after the research on labels. (1) `IO` and `Async` get no labels, and
    operations such as `Clock` give the precision. (2) Operations that ship are values to import,
    and their string keys stay inside. (3) The backlog gets a lint rule that allows `sync` and
    `promise` only in handlers and in files named as the edge. (4) The purity rule says that an
    environment holds plain data, and that anything that acts or changes is an operation. "Okay."
82. 2026-12-28. The backlog gets the type for plain data in `provide`, and the rule that a generic
    `traverse` is built from the type class. The coordinator may commit these and the pages of
    decisions 80 and 81 locally. "Okay, I'm satisfied, let's continue, I approve your requests."
83. 2026-12-28. The coordinator may commit the search for the monad laws locally, as a part of
    `bun run check`. `AGENTS.md` gets a line: a suggestion of a new feature of the types says whether
    anyone has searched for prior art. "Yes."
84. 2026-12-28. The coordinator may commit locally the fix of F47, the larger search, the repaired
    draft of the Lean statements and the pages. The comparison of the prototype with the Lean model
    becomes a part of the Lean workflow, which Ethan sees before a push. A new kind of program in
    the search goes into every set of programs, or the search page says why not. "Yes."
85. 2026-12-28. After the third attack on the Lean statements. (1) Ethan has read C2a and approved it
    for a proof. (2) The other claims get simpler. "A canceled run ends" becomes a claim of its
    own, with a later proof. A new claim says that a trace makes sense. C1b, C4 and C5 are restated.
    (3) The new forms must reject every bad trace and catch every planted mistake that the
    present ones do. A fresh agent then attacks them, for an estimated 400,000 to 500,000 tokens in
    all. "Approved."
86. 2026-12-28. The coordinator brings Ethan each claim of the Lean model by itself, as soon as it has
    passed an attack, and does not wait for the others. "Yes."
87. 2026-12-28. (1) Ethan has read C2b and approved it for a proof. (2) Rule 8 says that a canceled run
    ends unless a plain `finally` lets it go on, and the lint rule finds that. The way with two
    limits waits in the backlog. "Approved."
88. 2026-12-28. Ethan has read C3 and approved it for a proof, which comes after the one of C1b. If an
    error passes through `scoped` or `ensuring` after a cancellation, no `catch` outside gets it, and
    the run ends with it as a `Defect`, as rules 8 and 9 say. The coordinator may commit the simpler
    claims, the wording of rule 8 and the records locally. "Yes"
89. 2026-12-28. Ethan has read C1b and approved it for a proof, for an estimated 200,000 to 300,000
    tokens. The coordinator may commit the proof of C2b and the pages locally. "Yes."
90. 2026-12-28. A second reader and a prose review with at most two rounds come before the next push,
    for an estimated 250,000 to 350,000 tokens. The coordinator may push `main` when they are done.
    "Yes. You may push when you're done."
91. 2026-12-28. After both reviews. (1) The coordinator may commit their fixes and push `main`, with
    F50 listed as open. (2) After the push, a clause that throws becomes a checkpoint. That changes
    rule 8 and C3, and Ethan reads the new C3 before anyone proves it. (3) The coordinator may
    commit the proof of C1b locally after the push. "Yes."
92. 2026-12-29. (1) The coordinator may commit the fix of F50 locally, with the model, the oracle and
    the pages. (2) Ethan has read C3 in its new form, where a clause that throws is a checkpoint, and
    approved it for a proof by one agent, for an estimated 200,000 to 300,000 tokens. "Yes."
93. 2026-12-29. (1) The coordinator may commit the proof of C3 locally. (2) The evidence page may say
    that a claim is proved for the Lean model if its table says so, and not that the library is proved
    correct. (3) Ethan has read C4 and approved it for a proof, for an estimated 200,000 to 300,000
    tokens. (4) `AGENTS.md` gets two rules, about a comparison with one side changed and about each way
    in which code can end. "Yes"
94. 2026-12-29. Ethan has read C1c and approved it for a proof, which starts when the proof of C4 is
    back, for an estimated 200,000 to 300,000 tokens. "Yes"
95. 2026-12-29. Ethan has read C5, with its definition of an abort, and approved it for a proof, which
    starts when the proof of C1c is back, for an estimated 150,000 to 250,000 tokens. "Yes."
96. 2026-12-29. (1) The coordinator may commit the proof of C4 locally. (2) The last part of C1a, that a
    finite program ends if its steps do, becomes a claim of its own, C1e, with the same words and the
    same Lean. (3) Ethan has read the other five parts of C1a and approved them for a proof, which
    starts when the proof of C5 is back, for an estimated 200,000 to 300,000 tokens. "Yes."
97. 2026-12-29. (1) The coordinator may commit the proof of C1c and the split of C1a locally. (2) Ethan
    has read C1e and approved it for a proof, for an estimated 250,000 to 350,000 tokens. It was to
    start after the proof of C1a. "Yes. Any parallel work to do here?" The coordinator then started
    the proofs of C1a and C1e beside the one of C5, at the cost that Ethan had approved for each.
98. 2026-12-29. Work beside the three proofs. (1) The coordinator may commit two rows of the code style
    locally: combinators are curried (54), and a `TypeError` for a call that the types would refuse is
    the exception to the rule about throwing (52, 57). (2) An agent attacks C0 once a proof is done,
    for an estimated 150,000 to 250,000 tokens. (3) An agent checks the sources for C2b and C3, for
    60,000 to 100,000. (4) A fresh agent reads the fix of F50, for 80,000 to 120,000. (5) The
    coordinator may push a throwaway branch, `timing-slowdown`, for one timing run on GitHub, and
    delete it afterwards. "Yes."
99. 2026-12-29. (1) The coordinator may commit the fixes of F51 and F52 locally, with their tests. The
    commit also has a sentence in rule 8 about what is no checkpoint, the sources for C2b and C3, and
    what the timings can show. Two parts of C2b move to rule 4 of the evidence page. (2) The
    coordinator may commit the proofs of C5 and C1e locally. (3) The coordinator may push finished work
    to throwaway branches with names like `check/...` without a second reader, and deletes each one
    afterwards. A green run on GitHub on the exact commit counts as `verify`. The limit goes to about
    10 jobs at once. Ethan sees the new workflow for `bun run check` before its push. `main` keeps its
    rules. "Yew", and then "Yes".
100. 2026-12-29. (1) The coordinator may commit the proof of C1a locally, and the workflow `check.yml`,
     which Ethan has seen, with a limit of ten jobs. (2) The coordinator may push both to the throwaway
     branch `check/c1a`. (3) Ethan has read C1d and approved it for a proof, for an estimated 250,000 to
     350,000 tokens. "Yes."
101. 2026-12-29. Heavy runs go to GitHub, and local runs stay small. "I can run up to 10 projects
     simultaneously on this machine. We need everyone to do his or her bit to save compute locally."
102. 2026-12-29. (1) The coordinator may commit the proof of C1d locally with its pages, push that commit
     to the throwaway branch `check/c1d`, and delete the branch after its run. "Yes." (2) Ethan
     also asked: "And I still hear you talking about running computationally intensive but
     non-LLM-related processes locally. Why?" The coordinator had no good reason. It takes this to
     mean that no Lean build, search or planted mistake runs on the Mac, also if it is small.
103. 2026-12-29. (1) The coordinator may commit the findings F53 to F55 and the corrected front page
     locally. (2) A hook in this repository blocks the heavy commands of decision 102 on the Mac,
     for the coordinator and its agents. "Yes."
104. 2026-12-29. (1) `AGENTS.md` says that green runs on GitHub on the exact commit count as `verify`, in
     place of a local run before each commit. (2) The coordinator may send the Skills session its
     suggestion to run a new check over real past examples. "Yes."
105. 2026-12-29. The coordinator may commit the fixes of F53 to F55 locally, with the change of `AGENTS.md`
     and the pages. It then pushes that commit to a throwaway `check/...` branch. "Approved."
106. 2026-12-29. (1) The coordinator may commit the larger search locally and push it to a throwaway
     `check/...` branch. (2) It may push a second one, `check/tags-old`, with the new search on the code
     from before the fixes of F53 to F55. That needs one commit that never goes to `main`. (3) `AGENTS.md`
     says that the expected result of a test comes from a rule in the design. "Yes"
107. 2026-12-29. (1) The coordinator may push two throwaway branches with F53 and F54 put back, one in
     each, to see whether the new searches find them. Each has one commit that never goes to `main`.
     (2) A fresh agent reads the fixes of F53 to F55, for about 140,000 tokens. (3) Rule 9 says what
     happens if the tag of a stop changes. "Yes."
108. 2026-12-29. Ethan asked: "What is the best finished product?" (1) Rule 5 gets one simple sentence. If one
     cleanup throws the same error value more than once, each throw that nobody catches is still listed, but
     its place among the other errors is not promised. The library does not follow each error through the
     generators. (2) Rule 8 says that the runner does not look while a recovery closes its program. (3) The
     coordinator may commit the fix of F56, the changes of the rules and the pages locally, and run them on a
     throwaway `check/...` branch. "Yes."
109. 2026-12-29. Three reviews before the push to `main`, for about 330,000 tokens: a second reader for the
     fix of F56, a prose review of the changed pages, and one of the comments in the changed Lean files.
     "Yes."
110. 2026-12-29. (1) Rule 5 says that the place of an error is not promised if the same value is thrown more
     than once in a run. This replaces the sentence of decision 108, which was false in two cases. Rules 8
     and 9 get the wording that the reader of F56 proposed. (2) The coordinator may commit this locally, with
     the simpler code and the reviewed pages and comments. It then runs on a throwaway `check/...` branch.
     "Yes to those, then checkpoint for a reset of your context please."
111. 2026-12-29. The coordinator may push the 17 local commits, up to `2906aa3`, to `main`. The request said
     that no independent reader had read the last change in `exits.ts`, and that the prose reviews were not
     complete. "Yes."
112. 2026-12-29. The coordinator may commit the repairs of C0 locally, push that commit to the throwaway
     branch `check/c0`, and delete the branch after reading its runs. "Yes."
113. 2026-12-29. (1) A fresh agent reads the commit with the repairs of C0, `35b3aa7`, for an estimated 80,000
     to 120,000 tokens. (2) `AGENTS.md` asks for a search for changed rules when older prepared text is merged.
     "Yes."
114. 2026-12-29. (1) `AGENTS.md` asks for a program or trace against each sentence that says what a claim
     accepts, refuses or misses, and for a fresh reader before a push that changes words around a claim or a
     theorem. (2) The coordinator may commit the corrected words of C0 and two guards locally, push that commit
     to the throwaway branch `check/c0-words`, and delete the branch after reading its runs. (3) It may push
     `check/c0-old-reader`, with one commit that puts back the old reader and never goes to `main`, cancel its
     Check and Search runs, and delete it after reading the Lean run. "Yes."
115. 2026-12-29. The coordinator may push the two commits of the C0 repairs, up to `afcf83e`, to `main`. "Yes."
116. 2026-12-29. The coordinator may commit the draft of C0b on a local branch, `c0b`, push it to the
     throwaway branch `check/c0b`, commit and push corrections there until its runs are green, and then
     delete `check/c0b`. Nothing goes to `main` without another question. "Yes."
117. 2026-12-29. Once the runs of the draft of C0b are green, a fresh agent attacks the claim before Ethan reads
     it. "That step is pre-approved."
118. 2026-12-29. The coordinator may commit the second form of C0b on the local branch `c0b`, push it to
     `check/c0b`, commit and push corrections there until its runs are green, and then delete `check/c0b`.
     Nothing goes to `main`. "yes"
119. 2026-12-29. Ethan has read C0b in its second form, at `fdd9b43`, and approved it as the statement to prove.
     The plan of the proof and its cost come to Ethan separately. "Approved."
120. 2026-12-29. (1) The coordinator may commit `proof.yml` and the pages on `c0b`, and push to `check/c0b` until
     its runs are green. (2) A fresh agent reads the words of C0b and attacks its second form, for an estimated
     120,000 to 180,000 tokens. (3) Once `proof.yml` is on `main`, the coordinator may start it as often as the
     proof needs, and write the proof, for 80,000 to 150,000 tokens. "Yes. You may push." The coordinator takes
     the last sentence as the OK to push `c0b` to `main`, after the runs are green and the findings settled.
121. 2026-12-29. A fresh reader found one more limit of C0b after decision 119: the machine itself decides in which
     of its steps it asks the host. The approval stands with that limit stated. The coordinator may push `c0b` to
     `main` once its runs are green, and then start the proof. "Yes."
122. 2026-12-29. (1) The coordinator may commit the proof of C0b and its pages on `c0b`, and push to `check/c0b`
     until its runs are green. (2) A fresh agent compares the new words with the Lean, for an estimated 60,000 to
     100,000 tokens. (3) The coordinator may then push to `main`, once the findings are fixed. If one affects the
     claim, Ethan decides first. "Yes."
123. 2026-12-30. (1) The coordinator may run the attack on C0 again, on its stricter reader, with `proof.yml`, as
     often as it needs. (2) `AGENTS.md` asks to check a summary of a claim against each condition of its Lean
     definition. (3) Once C0 is settled, the coordinator may update the vendored skills to v8.0.0, in a local
     commit of its own. "Yes."
124. 2026-12-30. The backlog gets a lint rule for users that warns about one `run` for each item of a loop. It
     is built with the rule for a plain `finally`. Ethan asked: "Can we add this to a lint we can offer users of
     this tool?", and then "Yes."
125. 2026-12-30. (1) Cringle has the four layers of [layers.md](layers.md), with the interpreter in Program and
     `Exit` in Data. (2) The folders and the gate for imports come right after task 2, before the alpha.
     "1 and 3 yes". The state at the top of modules is still open. Ethan asked: "what alternatives should we
     consider? Or should Program allow this?"
126. 2026-12-30. After an outside review of the identity of operations: (1) a handler answers only its own operation and
     passes every other request outward. If nobody answers, the run is a `Defect` that names the key. `IO`,
     `Async` and `Scope` get tags of their own. There is no `Pending` entry in the types, so two operations with one
     name and the same types can compile and end in that `Defect`. The coordinator brings the wording of rule 10.
     (2) The counter of errors and the flag for closing go, once a replacement passes our tests. Until then they
     stay (F59). (3) `AGENTS.md` asks for a program that tries to break a special case or shared state before
     anyone proposes it. "Approved."
127. 2026-12-30. The new wording of rule 10 is approved, and the coordinator changes the prototype to follow it, with
     tests that fail first. "Yes." Ethan also asked: "Is there anything we can recover from that loss?" That is about
     the error when a second operation takes a key.
128. 2026-12-30. (1) The backlog gets the lint rule for keys: no key twice in a project, and each key starts with the
     name of its package. (2) The error of an unanswered request says where its operation was declared. (3) After the
     retrospective, the coordinator may commit this work locally, push that commit to the throwaway branch
     `check/rule-10` for the full runs, and then delete the branch. "Yes."
129. 2026-12-30. The rule in `AGENTS.md` about the ways in which a step can end also covers a design that Ethan is
     asked to approve. It asks for planted mistakes against new tests. "Yes."
130. 2026-12-30. (1) The coordinator may extend the search to two operations with one key, commit that locally with the
     change of `AGENTS.md`, and run it on the throwaway branch `check/same-key`. (2) Once those runs are green, it may
     start the second reader, for an estimated 100,000 to 140,000 tokens, and the prose review, for an estimated 100,000
     to 150,000. "Okay."
131. 2026-12-30. After the report of the second reader: (1) the coordinator puts the exact types of `handle` and the
     stricter `Operation` into the prototype, with tests that fail first, and adds the missing tests. (2) It works out
     what a correction of the Lean model involves, and brings Ethan the plan and its cost. C0 waits until then.
     (3) `AGENTS.md` asks for the layers of evidence with each change of a rule, and for a program on which the old
     model and the new code differ. "Yes."
132. 2026-12-30. (1) The design gets the new words of rule 10 for a request that no handler answers, and mentions such a
     request in rules 2 and 8. "The main idea" has the condition about two operations with the same key and types. (2) The
     coordinator may commit this locally and run it on the throwaway branch `check/exact`. (3) It may start on
     the correction of the Lean model. It brings Ethan the new wording of C0b before it changes that proof, and stops to
     ask if the cost passes 300,000 tokens. "Yes."
133. 2026-12-30. (1) The new words of C0b are approved as the statement to prove: the runner's failure is also recorded where
     nobody answers a request, or where a resource has no scope, with the error `unhandled`. The limit is that the machine could
     record it wrongly, which C0 has to rule out. The draft is `followsWorld` in `cringle-runs/model-rule10`. (2) The coordinator may
     commit the handoff page and the new message in `compare/names.mjs` locally. "Yes to both."
134. 2026-12-31. (1) The coordinator may commit the correction of the Lean model on `rule-10`, with the handoff page and the changed
     pages. (2) It may push that to the throwaway branch `check/model`, commit and push fixes there until its runs are green, and
     then delete the branch. (3) It may push `check/old-model`, with one commit that restores the old behavior and never goes to
     `main`, cancel its Check and Search runs, and delete it after reading the comparison, which has to report differences. "Yes."
135. 2026-12-31. (1) The coordinator may commit the evidence page, the README of the tracked model and the handoff page locally on
     `rule-10`, with the results of `400ed42`. (2) A fresh agent attacks the new words of C0b, compares them with the Lean code and
     reads the new prose, for an estimated 100,000 to 150,000 tokens. It may run `proof.yml` as often as it needs. "Yes."
136. 2026-12-31. (1) C0b gets its rule from before decision 133 back, with the new limit that a request nobody answers, or a
     resource without a scope, is recorded with a source of its own, `unanswered`, about which C0b says nothing. This replaces the
     words of decision 133. (2) C0 says where that source must and must not appear, and `By` gets the new case. (3) The grammar
     `unanswered` gets the four missing cases, and `mutants.txt` the invented failures and the mistake in a clause. (4) The
     coordinator repairs the wrong sentences that the reader found. It may commit this locally on `rule-10` and push to the
     throwaway branch `check/unanswered` until its runs are green, and then deletes that branch. It stops to ask at 200,000
     tokens. "Yes."
137. 2026-12-31. (1) The coordinator repeats the attack on C0 and adds programs with no handler and no scope around them.
     (2) A fresh agent attacks the new form of C0b and reads the new prose, for at most 150,000 tokens. (3) `AGENTS.md` asks for a
     planted machine for each exception that a claim gets. (4) The script that bundles drafts gets an option to assume no theorem
     of the edited files. The coordinator may commit the results and the rule locally on `rule-10`. "Yes."
138. 2026-12-31. (1) C0 is approved as the statement to prove, in the form of `79c1328`. Ethan read it in plain language, with four limits:
     it is about the Lean model, it trusts the record of what the caller and the host did, a run that stops early counts as the
     start of a run, and a misreading that both descriptions share does not show. (2) The proof of C0 and the session of task 2 go
     on at the same time. The proof stops to ask at 700,000 tokens. "Yes, begin work on it please."
139. 2026-12-31. The session of task 2 runs only light checks on the Mac, and its page lists them. The
     configuration of tarlatan changes to match. The full check of the finished code runs on GitHub, on a throwaway branch that the
     coordinator deletes afterwards. Nothing goes to `main`. "We're supposed to be doing all heavy stuff on GH."
140. 2026-12-31. (1) The session of task 2 gets one more round of correction, its third. It repairs the types for a tag from an
     enum and for an error with a symbol as a key, and closes three gaps in the tests. A review after it that finds something major
     goes back to Ethan. (2) The proof of C0 may use 1,050,000 tokens in total. It had used about 790,000, which was over the
     limit of decision 138. One agent works at a time, and the coordinator reads what each one used before it starts the next. It
     comes back to Ethan at 950,000 if the last three parts have no proof by then. "Yes"
141. 2026-12-31. (1) Tests alone are enough evidence for `pipe`, as an exception to rule 3 of the evidence standard. (2) The
     coordinator closes the session of task 2 and commits its code locally on `rule-10`. (3) The agent for the last part of the
     proof of C0 may run past 950,000 tokens, within the limit of 1,050,000. (4) `AGENTS.md` gets a rule about the budget of
     agents, once the coordinator has talked to the Skills session about its unit. (5) `AGENTS.md` gets a rule to also write
     programs that a new type must refuse. "Yes. Talk to skills agent about the budget units."
142. 2026-12-31. (1) The coordinator commits the code of task 2, which it had held until Ethan knew that its token figures were
     too low. Each figure was the size of an agent's last context. (2) `AGENTS.md` gets the rule about the budget of agents, with the
     words that the coordinator and the Skills session worked out. (3) The coordinator moves the proof of C0 into the repository, commits it
     on `rule-10`, and runs it on a second throwaway branch. C0 counts as proved once those runs are green. "Yes"
143. 2026-12-31. A fresh reader compares the words and comments of `rule-10` with the code. The coordinator may commit the fixes locally and
     check them on a throwaway branch. "Yes."
144. 2026-12-31. Rule 10 of the design gets new words about a request that no handler answers in cleanup. No `catch` sees the error,
     except in the library's own cleanup, and in a plain `finally` rule 2 applies. The prototype and the Lean model did this
     already. "Yes."
145. 2026-12-31. `rule-10` goes to `main` at `c059ee2`. "Yes."
146. 2026-12-31. The coordinator starts the layers task: it writes the page, has Codex review it, and runs it through tarlatan. "Yes, start
     the layers task."
147. 2027-01-01. The first launch of the layers session ended as incomplete, and tarlatan refuses to go on from there. (1) The coordinator backs up the layers session, puts the saved files back as a change that it logs, and launches the
     implementer again. (2) The planted mistakes for the layers gate may run on the Mac, at most four at a time. Decision 102 stays
     in force for everything else. "Yes."
148. 2027-01-01. The layers session gets a third correction, beyond its limit of two, because TypeScript still followed a symbolic link that the gate had refused (F10), and for the backslash in the name of the
     folder (F9). These are numbers of that session. "Yes."
