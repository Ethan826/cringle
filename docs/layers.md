# Layers

The code of Cringle is in `src`, and each file there is in one of four folders. This page says what belongs in each folder, what each may
import, and how we check that. Ethan approved the four layers on 2026-12-30 ([decision 125](decisions.md)).

The main rule is that data never imports programs. `Option` is a plain value. A program describes work that can wait, open files and clean up, and a run is
one execution of a program. If you only want `Option`, you load no code that runs programs.

## The four layers

Outside work means anything that reaches beyond the program's own values, such as reading a file, asking the clock or waiting for a promise.

| Layer | What goes in it | May import |
| --- | --- | --- |
| `generic` | Helpers that refer to none of Cringle's own types, such as `pipe` and the checks of a function's arguments. | `generic` |
| `data` | Plain values: `Option`, `Result` and later `Exit`, the record of how a run ended. | `generic`, `data` |
| `program` | The type `Program`, and everything that decides how a program behaves. That includes the requests that it makes and how it is closed after it stops. | `generic`, `data`, `program` |
| `run` | The three functions that start a program: `run`, `runSyncExit` and `runPromiseExit`. They do the outside work that they accept: `run` accepts none, `runSyncExit` accepts work that finishes at once, and `runPromiseExit` also waits for promises. | all four |

Today `src` has only `generic` and `data`. The other two folders will be added with their first files. Programs exist in the
[prototype](../sketch/tracked/README.md), which follows the [design](design.md), and in an older sketch, `sketch/do`.

Users will import a module by its public name, so they never see the folders.

### What will join each layer

These parts exist in the prototype or in the sketch, and not yet in `src`. The table leaves out `Exit` and the functions in `run`, which the table above has.

| Layer | Parts |
| --- | --- |
| `generic` | The type classes, which are interfaces for types with the same operations. `Functor`, for example, is for every type that has a `map`. The type lambdas. TypeScript has no way to pass `Option` to an interface without a type argument, as in `Functor<Option>`, and a type lambda stands for `Option` there. A shared check of the field `_tag`. |
| `data` | The implementations of the type classes for `Option` and `Result`. The blocks `Option.gen` and `Result.gen`. In such a block, `yield*` takes the value out of a `Some` or a `Success`. At a `None` or a `Failure` the block stops, and the `None` or the `Failure` is the result of the block. |
| `program` | Steps, such as `sync` for work that finishes at once. Handlers, which answer the requests of a program. Recovery, with which a program continues after a failure. Scopes, which close what was opened in them. The interpreter, which the next paragraph explains. |

The interpreter chooses the next step, looks for a cancellation at the right moments and works out how the run ended. It does no outside work itself. In
the prototype it shares the file `run.ts` with the three functions that start a program. In `src` it goes in `program`, because it makes decisions, and all
three functions must get the same ones. The functions do the steps that the interpreter chooses. A caller can cancel `runPromiseExit` with an abort signal, the object with which
JavaScript tells running work to stop.

## The rules for files

A script, [`tools/layers.mjs`](../tools/layers.mjs), checks these rules. We call such a script a gate. `bun run gates` runs this one and most of the others.

1. Each file is a `.ts` file, directly in one of the four folders. Its name has only letters, digits, `-`, `_` and `.`. Beside the folders, only
   `tsconfig.json` is allowed. Nothing is a symbolic link.
2. A file imports only what the table allows. An import counts even if it is only for a type.
3. No two files import each other, directly or through others, and no file imports itself.
4. A file in `src` imports no package, and no module of Node.
5. `Option` imports no other data type. `Result` may import `Option`, and `Exit` may import both. The name of a file in `data` starts with the type that it
   belongs to, as in `option-map.ts`.
6. An import is the shortest relative path to a `.ts` file, such as `../generic/pipe.ts`. It is written as plain text, so that the gate can read it.

The comments at the top of the script have the details and list what the gate cannot see, such as code that is loaded with `eval`.
The gate also cannot tell whether a file in `run` makes a decision that belongs in `program`. A reviewer has to look for that.

`bun run gates` also runs two tests about loading. One bundles `Option`, `Result` and `pipe`, each alone, and compares the files that Bun read with a list. If `Option`
ever loads code from `program` or `run`, that test fails. The other checks that the TypeScript compiler reads every file in `src`.

Later, `yield*` in a program will also accept an `Option` or a `Result`. For that, TypeScript has to accept them as programs, and it compares only the shape of two types. What
makes a program is an iterator, the method that `yield*` calls. An `Option` and a `Result` will get that method, and their files in `data` will not import the type
`Program`. A test in `program` will check that both fit.

## Where the layers come from

The layers follow the decision-core architecture, with a check of the imports ([decision 47](decisions.md)). In this architecture, all code that decides something does no
outside work, and a thin layer around that code does the outside work. Ethan also wants small modules that can be imported alone ([decision 64](decisions.md)).

Hodos, another library of Ethan's, for file paths and routes, uses the same architecture.

| Cringle | Hodos | Difference |
| --- | --- | --- |
| Data | Domain | None that matters here |
| Program | Features | None that matters here |
| Run | Runtime, which is empty so far | Runtime may not import Features. Our layer `run` imports the interpreter, because it is also where the parts of the library are put together. |
| None | Format | Cringle parses no text. |
| None | Facade, with the public functions | Users of Cringle import the modules themselves. |

Hodos also has a layer called Program, where its parts are put together. It is not our Program.

On 2026-12-30 we assigned the files of `src`, the prototype and the sketch to the layers and read their imports with the TypeScript parser. We left out `sketch/do/core.ts`, which
only exports other files again.

- The table forbids one import in the prototype. Its `exit.ts`, which is data, imports `isTagged` and the type `Stop` from `signals.ts`, which belongs to
  `program`. In `src`, `isTagged` will go in `generic`, and `Stop` in `data`.
- In the sketch, `option.ts`, `result.ts` and `stop.ts` import each other, which rule 3 forbids. The files in `src` do not.
- `Option.gen` needs no code from `program`. The version in the sketch runs its block by itself. It also closes the block after a stop, so that the cleanup in each `finally` runs. A bundle of `Option.gen` has only the code for these two jobs and the files
  of `Option`, `pipe` and the type classes. Cleanup works without `program` too: after such a block has stopped, its `finally` can still use `yield*` on an `Option` that
  has a value, on Bun and Node.

## State that a module keeps

*This section and the next are about programs. They use words that the [design](design.md) explains, such as handler, scope and `Defect`.*

The goal is that no module in `src` keeps state that changes. Such state outlives a run, and two loaded copies of the library do not share it. The
prototype had three pieces of it. After an outside review on 2026-12-30, we removed one. The other two are still there, and Ethan decided that they go
once a replacement passes our tests ([decision 126](decisions.md)).

| State | What went wrong | Now |
| --- | --- | --- |
| The set of names that operations had taken. An operation is a request that a program can make, and its name is its key, such as `"shop/Price"`. | Each copy of the library had its own set, so the library missed a clash between two copies. The library also refused a module that was loaded again ([F58](findings.md)). | Removed |
| A counter that puts caught errors in order | Each copy has its own counter. If one program uses blocks from two copies, earlier runs can reverse the order of its cleanup errors ([F59](findings.md)). | Stays until a replacement passes our tests |
| A flag that is true while the library closes a program after it stopped | A handler from another copy does not see the flag, so an ordinary `finally` in the program can end early ([F59](findings.md)). | Stays until a replacement passes our tests |

Without the set, each request says which operation made it. A handler answers only requests of its own operation. It passes a request of
any other operation outward, even if the two operations have the same key. If no handler answers, the run ends as a `Defect` that names the key. This is
different for a request in cleanup and for a run that was canceled first, and rule 10 of the [design](design.md#rules) says what happens then. In
a first trial, a handler threw an error when it met a request of another operation with the same key, and a `catch` in the program could hide that error.

The library makes requests of its own: `IO` for work that finishes at once, `Async` for a wait, and `Scope` for something that has to be closed. These three were once operations with keys that nobody else could use. Now the library tells them apart by their `_tag`,
as it does `None` and `Failure`. A user may call an operation `cringle/IO` without a clash.

The types can still be wrong in one case. The type of a program lists what it may ask for. If two operations have the same key and the same types, their
requests have one type, and a handler for one operation removes the requests of both from the list. The program then compiles, although one request has no handler, and the run
ends as a `Defect`. The outside reviewer proposed another entry in the list, `Pending`, for a
request that may still be open. Every handled program would keep that entry, also when nothing is wrong. Ethan decided against it (decision 126).

The outside reviewer also proposed a replacement for the counter and the flag. There, each run has its own counter and flag, and blocks ask the
function that started the run for them. That fixes the last two rows of the table, and two of our tests fail. In one, a block that had stopped while it called another goes on, which breaks rule 1 of the
design. In the other, a loop in a canceled program is still running after it has gone around 300 times. The version needs more work before we can use it.

## Why the keys of operations are text

Keys stay text, because the compiler's messages then name the operation, and declaring an operation takes one line. We tried
two other ways on 2026-12-30, in small models on Bun and Node.

A **symbol for each operation** gives two operations with one name different types. If only one has a handler, the
program does not compile. But:

- The symbol has to be exported. Otherwise a package that exports a program built from the operation has to write out the type of that program, or
  TypeScript refuses the package with error TS2527.
- An exported symbol can be used for two operations ([F16](findings.md)), so the handler still has to compare them.
- If a function declares the symbol, two calls of the function give two operations with one type ([F33](findings.md)). A handler for one then removes both from the type, so a program that lacks the other handler compiles and
  ends with an error, and no wrong handler answers.
- The compiler's message for a missing handler says `unique symbol` in place of the operation's name.
- Each operation takes two declarations.

A **new type for each operation** works without a symbol. It can come from a class or from a callback. An ordinary call in TypeScript cannot
return a new type.

- A class with a private field of its own gives each operation another type, and the compiler's message has the
  class's name. If somebody forgets the private field, two classes have the same type, without a warning.
- In a trial, a function took a callback, and each call gave the callback an operation with a type of its own, as in
  `withOperation<string, number>()(price => ...)`. A handler for one operation does not remove another, and the case of
  F33 cannot arise. The cost is that a module cannot export such an operation. All code that uses it must be inside
  the callback or take it as an argument.

## Still open

- A replacement for the counter and the flag.
- What `Option.gen` does if a block has stopped at an `Option` without a value and its `finally` stops at another. The sketch throws an error. An
  `Option` has no place for a cleanup error, and no rule of the design covers this case. We can decide this in the task about `Option.gen`.
