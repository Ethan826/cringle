import type { None, Option } from "../do/option.ts";
import { pipe } from "../do/pipe.ts";
import { fail, type Failure, type Result } from "../do/result.ts";
import * as Effects from "./effects.ts";
import {
  acquireRelease,
  addFinalizer,
  promise,
  scoped,
  sync,
  tryPromise,
} from "./effects.ts";
import type { Async, IO, Scope, Step } from "./effects.ts";
import { ensuring } from "./exits.ts";
import { handle, handleWith, operation } from "./handler.ts";
import { fn, gen, monad, succeed, type Program } from "./program.ts";
import { replace } from "../do/core.ts";
import type { Request } from "./signals.ts";
import { catchNone, catchTag } from "./recover.ts";
import { run, runPromiseExit, runSyncExit } from "./run.ts";

type Equal<X, Y> =
  (<T>() => T extends X ? 1 : 2) extends <T>() => T extends Y ? 1 : 2
    ? true
    : false;
const same = <X, Y>(_: Equal<X, Y>): void => {};

const makeLog = operation<string, void>();
const log = makeLog("Log");
type Log = Request<"Log", string, void>;

// Every way to reach the outside is listed, and a handler swaps its entry.
const greet = gen(function* () {
  yield* log("starting");
  return 42;
});
same<typeof greet, Program<number, Log>>(true);
const toConsole = handle(log, line => sync(() => console.log(line)));
const toServer = handle(log, () => promise(async () => {}));
const silent = handle(log, () => succeed(undefined));
const printed = toConsole(greet);
const sent = toServer(greet);
const quiet = silent(greet);
same<typeof printed, Program<number, IO>>(true);
same<typeof sent, Program<number, Async>>(true);
same<typeof quiet, Program<number, never>>(true);

// Each runner accepts only the effects it can perform.
run(quiet);
runSyncExit(printed);
runPromiseExit(sent);
// @ts-expect-error IO is still listed
run(printed);
// @ts-expect-error this runner cannot wait
runSyncExit(sent);
// @ts-expect-error log has no handler
runPromiseExit(greet);

// Substitution. More outcomes may be listed than can occur, never fewer.
declare const option: Option<number>;
declare const result: Result<number, "bad">;
declare const closed: Program<number, never>;
type Wide = Program<number | string, None | Failure<"bad" | "worse"> | Async>;
const wider: Wide[] = [option, result, closed, sent];
// @ts-expect-error a failure cannot disappear
const narrower: Program<number, None> = result;

// try lists IO and its failure.
const parsed = Effects.try({
  try: () => 1,
  catch: () => ({ _tag: "BadJson" }),
});
same<typeof parsed, Step<number, IO | Failure<{ readonly _tag: "BadJson" }>>>(
  true,
);
const fetched = tryPromise({ try: async () => 1, catch: () => "offline" });
same<typeof fetched, Step<number, Async | Failure<"offline">>>(true);

// Recovery removes one failure and keeps the rest.
type BadJson = { readonly _tag: "BadJson"; readonly text: string };
type Late = { readonly _tag: "Late" };
declare const risky: Program<number, None | Log | Failure<BadJson | Late>>;
const caught = pipe(
  risky,
  catchTag("BadJson", error => succeed(error.text)),
);
same<typeof caught, Program<number | string, None | Log | Failure<Late>>>(true);
const both = pipe(
  caught,
  catchTag("Late", () => succeed(0)),
);
pipe(
  caught,
  // @ts-expect-error the program has no failure with this tag
  catchTag("Lost", () => succeed(0)),
);
same<typeof both, Program<number | string, None | Log>>(true);
const present = pipe(
  both,
  catchNone(() => fail("missing")),
);
same<typeof present, Program<number | string, Log | Failure<"missing">>>(true);

// A scope removes itself and lists the effects of its releases.
const opened = acquireRelease(
  promise(async () => "file"),
  file => log(file),
);
same<typeof opened, Program<string, Async | Scope<Log>>>(true);
const block = gen(function* () {
  yield* addFinalizer(sync(() => {}));
  return yield* opened;
});
const used = scoped(block);
same<typeof used, Program<string, Async | Log | IO>>(true);
// @ts-expect-error a scope is still open
runPromiseExit(silent(block));

// Cleanup may have effects and may not stop.
const logged = ensuring(log("done"))(closed);
same<typeof logged, Program<number, Log>>(true);
// @ts-expect-error cleanup cannot fail
ensuring(fail("cleanup"));
// @ts-expect-error a release cannot fail
addFinalizer(fail("release"));

// A handler can change the final value.
const collect = handleWith(log, () => {
  const lines: string[] = [];
  return {
    answer: line =>
      gen(function* () {
        lines.push(line);
      }),
    result: (value: number) => ({ value, lines }),
  };
});
const collected = collect(greet);
same<typeof collected, Program<{ value: number; lines: string[] }, never>>(
  true,
);

const load = fn(function* load(id: string) {
  yield* log(id);
  return id.length;
});
same<typeof load, (id: string) => Program<number, Log>>(true);

// A function written for any Functor works on programs and keeps the effects.
const replaceIn = replace(monad);
const replaced = pipe(greet, replaceIn("done" as string));
same<typeof replaced, Program<string, Log>>(true);

// The compiler cannot check that a clause is pure. The first handler tells the
// truth about a counter outside the run. The second hides it, and it compiles.
const next = operation<void, number>()("Next");
const asksNext = gen(function* () {
  return yield* next();
});
let count = 0;
const honest = handle(next, () => sync(() => ++count))(asksNext);
same<typeof honest, Program<number, IO>>(true);
// @ts-expect-error run refuses the outside work that the type lists
run(honest);
const hidden = handle(next, () => succeed(++count))(asksNext);
same<typeof hidden, Program<number, never>>(true);
run(hidden);
