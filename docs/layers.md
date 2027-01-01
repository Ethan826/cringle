# Layers

**Ethan approved the layers on 2026-12-30** ([decision 125](decisions.md)). Ethan had chosen the
decision-core architecture with a check of the imports ([decision 47](decisions.md)), and small modules
([decision 64](decisions.md)). This page says which layers Cringle will have and what each may import. The decision-core architecture
keeps every decision in code that does no outside work, with a thin layer around it that does the work.

Three bodies of code appear here. `src` is the library, which has only `Option`, `Result` and `pipe` so far. The
[prototype](../sketch/tracked/README.md) follows the [design](design.md) and has programs, handlers and cleanup.
The first sketch, in `sketch/do`, is older.

## The four layers

The main rule is that data never imports programs. If you only want `Option`, you load no code that
runs effects.

| Layer | What goes in it | May import |
| --- | --- | --- |
| Generic | `pipe`, type lambdas, the type classes, and the checks of arguments and of the `_tag` field. Nothing here refers to a type of Cringle. | Generic |
| Data | `Option`, `Result` and `Exit`, with their instances and the blocks `Option.gen` and `Result.gen`. | Generic, Data |
| Program | The type `Program` and everything that decides how a program behaves. That includes what a program yields to its runner, how it is closed after an exit, handlers, recovery, scopes, steps such as `sync`, and the interpreter. | Generic, Data, Program |
| Run | `run`, `runSyncExit` and `runPromiseExit`. They do the work that the interpreter asks for, wait for promises and make abort signals. | All four |

Each layer gets a folder in `src`. Today there are two, `src/generic` and `src/data`. The other two are added with their first files. Users will import a module by
its public name, so they never see the folders.

The interpreter decides which step comes next, when to look for a cancellation and which exit the run
has. It does no outside work itself. In the prototype it shares the file `run.ts` with the runners. In `src` it
goes in Program, because the three runners must agree on every decision.

## How this compares with Hodos

Hodos is another library of Ethan's, for file paths and routes. It uses the same architecture, so the two can be
compared.

| Cringle | Hodos | Difference |
| --- | --- | --- |
| Data | Domain | None that matters here |
| Program | Features | None that matters here |
| Run | Runtime, which is empty so far | Runtime may not import Features. Our runners import the interpreter, because they also connect the parts. |
| None | Format | Cringle parses no text. |
| None | Facade, with the public functions | Users of Cringle import the modules themselves. |

Hodos also has a layer called Program, which connects the parts. It is not our Program.

## Rules for modules

1. An import counts even if it is only for a type.
2. No two files import each other, directly or through others.
3. A file in `src` imports no package.
4. `Option` imports no other data type. `Result` may import `Option`, and `Exit` may import both.
5. The data files do not import the type `Program`. An `Option` and a `Result` will have the iterator that a program
   needs, and TypeScript compares only the shape. A compiler test in Program will check that both types fit.

A new gate, `tools/layers.mjs`, will check rules 1 to 4 and the table. A file outside the four folders fails,
and so does an import that the gate cannot read. A second test will bundle `Option` alone and
fail if the bundle has code from Program or Run. The gate will see imports only. It cannot tell whether a
file in Run makes a decision, so a reviewer has to look for that.

The gate is the next task. It comes before the first version on npm.

## State at the top of a module

The goal is that no module in `src` has state that changes. The prototype had three pieces of such state. After an
outside review on 2026-12-30, one was removed, and Ethan decided that the other two go once a replacement passes our tests
([decision 126](decisions.md)). This section uses words that the [design](design.md) explains, such as handler and scope.

| State | What went wrong | Now |
| --- | --- | --- |
| The set of keys that are taken | Each loaded copy of the library had its own set, so a clash between two copies was missed. A module that was loaded again was refused ([F58](findings.md)). | Removed |
| A counter that puts caught errors in order | Each copy has its own counter. If one program uses blocks from two copies, earlier runs can reverse the order of its cleanup errors ([F59](findings.md)). | Stays until a replacement passes our tests |
| A flag that is true while the library closes a program after an exit | A handler from another copy does not see the flag, so an ordinary `finally` in the program can end early ([F59](findings.md)). | Stays until a replacement passes our tests |

**Operations.** An operation has a key, such as `"shop/Price"`, and each request says which operation made it. A
handler answers only requests of its own operation. It passes every other one outward, even if that operation
has the same key. If no handler answers, the run ends as a `Defect` that names the key, unless the request
came from the library's cleanup or the run was canceled first. Rule 10 of the
[design](design.md#rules) has the details. In a first trial the handler threw an error for such a request, and a
`catch` in the program could hide it.

**`IO`, `Async` and `Scope`** were operations with keys that nobody else could use. They have tags of their own
now, as `None` and `Failure` do. A user may call an operation `cringle/IO` without a clash.

**The types can still be wrong in one case.** If two operations have the same key and the same types, their
requests have one type. A handler for one then removes both from the program's list of effects. The review proposed
another entry in that list, `Pending`, for a request that may still be open. Every handled program would keep that
entry, also when nothing is wrong. Ethan decided against it (decision 126).

**A replacement for the counter and the flag.** In the review's version, each run has its own counter and flag,
and blocks ask the runner for them. That fixes both cases of F59, and two of our tests fail. In one, a caller that had
stopped goes on, which breaks rule 1 of the design. In the other, a canceled loop is still running after 300
rounds. The version needs more work before we can use it.

### Why keys are text

Keys stay text, because the compiler's messages then name the operation, and declaring one takes one line. We tried
two other ways on 2026-12-30, in small models on Bun and Node.

A **symbol for each operation** gives two operations with one name different types. If only one has a handler, the
program does not compile. But:

- The symbol has to be exported. Otherwise a package that exports a program built from the operation
  needs a written type for it (TS2527).
- An exported symbol can be used for two operations ([F16](findings.md)), so the handler still has to compare them.
- A function that declares the symbol gives two operations with one type ([F33](findings.md)). The program compiles and
  ends with an error, and no wrong handler answers.
- The compiler's message for a missing handler says `unique symbol` in place of the operation's name.
- Each operation takes two declarations.

A **new type for each operation** can come from a class or from a callback. An ordinary call in TypeScript cannot
return one.

- A class with a private field of its own gives each operation another type, and the compiler's message has the
  class's name. If somebody forgets the private field, two classes have the same type, without a warning.
- A callback that is generic in the key gives a new type for each call, as in
  `withOperation<string, number>()(price => ...)`. A handler for one operation does not remove another, and the case of
  F33 cannot arise. The cost is that a module cannot export such an operation. All code that uses it must be inside
  the callback or take it as an argument.

## The layers on the existing files

On 2026-12-30 we assigned the files of `src`, the prototype and the first sketch to these layers and read their
imports with the TypeScript parser. We left out `sketch/do/core.ts`, which only exports other files again.

- One import breaks the table. `exit.ts` takes `isTagged` and the type `Stop` from `signals.ts`, which
  belongs to Program. In `src`, `isTagged` will go in Generic, and `Stop` in Data.
- `option.ts`, `result.ts` and `stop.ts` in the first sketch import each other, which rule 2 above forbids. The
  files in `src` do not.
- `Option.gen` needs no code from Program. The version in the first sketch closes its block by itself,
  and a bundle of it has only the files of `Option`, `pipe`, the type classes and a small driver. After an exit,
  the `finally` of such a block can still use `yield*` on a present option, on Bun and Node.

## Still open

- A replacement for the counter and the flag.
- What `Option.gen` does if a block has stopped at an absent option and its `finally` stops at another. The first
  sketch throws an error. An option has no place for a cleanup error, and no rule of the design covers this case. It
  can wait for the task about `Option.gen`.
