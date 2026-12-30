# Layers

**Ethan approved the layers on 2026-12-30** ([decision 125](decisions.md)). Ethan chose the decision-core architecture
and a check of the imports ([decision 47](decisions.md)), and small modules
([decision 64](decisions.md)). This page says which layers Cringle has and what each may import.

## The four layers

The main rule is that data never imports programs. If you only want `Option`, you load no code that
runs effects.

| Layer | What goes in it | May import |
| --- | --- | --- |
| Generic | `pipe`, type lambdas, the type classes, and the checks of arguments and tags. It knows no type of Cringle. | Generic |
| Data | `Option`, `Result` and `Exit`, with their instances and the blocks `Option.gen` and `Result.gen`. | Generic, Data |
| Program | The type `Program` and everything that decides how a program behaves: signals, closing, handlers, recovery, scopes, steps such as `sync`, and the interpreter. | Generic, Data, Program |
| Run | `run`, `runSyncExit` and `runPromiseExit`. They do the work that the interpreter asks for, wait for promises and make abort signals. | All four |

Each layer is a folder in `src`, such as `src/data`. Users import a module by its public name, so they
never see the folders.

The interpreter decides which step comes next, when to look for a cancellation and which exit the run
has. It does no outside work itself. In the prototype it shares the file `run.ts` with the runners.
Here it moves to Program, because the three runners must agree on every decision.

## How this compares with Hodos

Hodos reads and writes text in a layer called Format. Cringle parses no text and leaves that layer out.
Hodos also has a Facade with its public functions. In Cringle, users import the modules themselves. Data matches
Domain, and our Program layer matches Features. Run does the outside work, as Runtime does in that
architecture. Runtime may not import Features there, but our runners do import the interpreter: they
also connect the parts, which is the job of the layer that Hodos calls Program.

## Rules for modules

1. An import counts even if it is only for a type.
2. No two files import each other, directly or through others.
3. A file in `src` imports no package.
4. `Option` imports no other data type. `Result` may import `Option`, and `Exit` may import both.
5. An `Option` or a `Result` has the iterator that a program needs. TypeScript compares the shape, so
   the data files do not import the type `Program`. A compiler test in the tests of Program checks that they fit.

A new gate, `tools/layers.mjs`, will check rules 1 to 4 and the table. A file outside the four folders fails,
and so does an import that the gate cannot read. A second test bundles `Option` alone and
fails if the bundle has code from Program or Run. The gate sees imports only. It cannot tell whether a
file in Run makes a decision, so a reviewer has to look for that.

## State at the top of a module

**Ethan approved this direction on 2026-12-30** ([decision 126](decisions.md)), after an outside review. Rule 10
of the [design](design.md#rules) has the words. No module in `src` has state that changes. The
prototype has three pieces, all in the Program layer.

| State | What goes wrong | Proposal |
| --- | --- | --- |
| The set of keys that are taken | It misses a clash between two loaded copies, and refuses a reloaded module ([F58](findings.md)). | Removed |
| A counter that puts caught errors in order | If one program uses blocks from two copies, runs that came before can reverse the order of its cleanup errors ([F59](findings.md)). | Remove it, once a replacement passes our tests |
| A flag that is true while a program closes | A handler from another copy does not see it, so a plain `finally` ends early ([F59](findings.md)). | The same |

**Operations.** Each request says which operation made it. A handler answers only requests of its own operation
and passes every other one outward, also one with the same key. If no handler answers, the runner ends the
program as a `Defect` that names the key. Outside cleanup, no `catch` in the program sees that error. A first version threw
an error in the handler, and a `catch` in the program could hide it.

**`IO`, `Async` and `Scope`** become signals with tags of their own, as `None` and `Failure` are. They need no
special keys, and a user's operation called `cringle/IO` has nothing to do with them.

The prototype has both changes.

**The types can still be wrong in one case.** Two operations with the same key and types have one type, so a
handler for one removes both from the list. The review proposes a new entry, `Pending`, that says so. Then
every handled program keeps an entry, also in the ordinary case, and seven of our type tests and two others fail.

**A replacement for the counter and the flag.** In the review's version, each run has its own counter and flag, and blocks ask
the runner for them. That fixes both cases of F59. But two of our tests fail with it. In one, a caller that had
stopped goes on, which breaks rule 1. The version needs more work before we can use it.

### Symbols in place of text

Ethan asked on 2026-12-30 about a private symbol for each operation. A small trial, apart from the
prototype, shows this on Bun and Node:

- Two operations with one name get different types. If only one has a handler, the program does not compile.
- The symbol has to be exported. Otherwise a package that exports a program built from the operation
  needs a written type for it (TS2527).
- An exported symbol can be used for two operations (F16), so the handler still has to compare declarations.
- A function that declares the symbol gives two operations with one type (F33). The program compiles and
  ends with an error, and no wrong handler answers.
- The compiler's message for a missing handler says `unique symbol` in place of the operation's name.
- Each operation takes two declarations.

### A fresh type for each operation

Ethan also asked about a type that is new for each operation, as `gensym` makes a new name. An ordinary call
in TypeScript cannot return one. The trial tried two other ways:

- A class with a private field of its own gives each operation another type, and the compiler's message has the
  class's name. If somebody forgets the private field, two classes have the same type, without a warning.
- A callback that is generic in the key gives a new type for each call, as in
  `withOperation<string, number>()(price => ...)`. A handler for one operation does not remove another, and
  an operation cannot leave the callback with its type. That would also prevent F33. But a module cannot export such an operation,
  so all code that uses it must be inside the callback or take it as an argument.

## What a trial showed

On 2026-12-30 I assigned the files of the prototype and of `src` to these layers and read their
imports with the TypeScript parser. I left out `sketch/do/core.ts`, which only exports other files again.

- One import breaks the table. `exit.ts` takes `isTagged` and the type `Stop` from `signals.ts`, which
  belongs to Program. `isTagged` moves to Generic, and `Stop` moves to Data.
- `option.ts`, `result.ts` and `stop.ts` in the first sketch import each other, which rule 2 forbids. The
  files in `src` do not.
- `Option.gen` needs no code from Program. The version in the first sketch closes its block by itself,
  and a bundle of it has only the files of `Option`, `pipe`, the type classes and its small driver. In its
  `finally`, `yield*` of a present option works on Bun and Node.

## Still open

1. The section about state.
2. If a block of `Option.gen` has stopped and its `finally` stops too, the sketch throws an error. An
   option has no place for a cleanup error, and no rule of the design covers this case. It can wait for the
   task about `Option.gen`.

The folders and the gate come right after task 2 and before the alpha.
