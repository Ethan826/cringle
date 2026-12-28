// Programs from the review that must not compile. Removing an effect needs
// evidence that the handler covers all of it.
import { pipe } from "../do/pipe.ts";
import type { Failure } from "../do/result.ts";
import { handle, handleWith, operation, type Operation } from "./handler.ts";
import { acquireRelease, sync } from "./effects.ts";
import { gen, succeed, type Program } from "./program.ts";
import { catchTag } from "./recover.ts";
import type { Request } from "./signals.ts";

type A = { readonly _tag: "A"; readonly a: number };
type B = { readonly _tag: "B" };
declare const risky: Program<number, Failure<A | B>>;
declare const dynamicTag: "A" | "B";
declare const wideTag: string;
declare const loose: Program<number, Failure<{ readonly _tag: string }>>;
declare const paired: Program<number, Failure<{ readonly _tag: "A" | "B" }>>;

pipe(
  risky,
  // @ts-expect-error B1: the runtime handles one of the two tags
  catchTag(dynamicTag, () => succeed(1)),
);
pipe(
  loose,
  // @ts-expect-error B1: a wide tag covers failures it does not handle
  catchTag(wideTag, () => succeed(1)),
);
// An error that may have another tag stays, and the callback sees its value.
const kept: Program<number, Failure<{ readonly _tag: "A" | "B" }>> = pipe(
  paired,
  catchTag("A", error => {
    const tag: "A" = error._tag;
    return succeed(tag.length);
  }),
);
// @ts-expect-error B1: that error may still occur
const lost: Program<number, never> = pipe(
  paired,
  catchTag("A", () => succeed(1)),
);

const Left: unique symbol = Symbol("Left");
const Right: unique symbol = Symbol("Right");
const make = operation<string, number>();
const left = make(Left, "left");
const right = make(Right, "right");
// @ts-expect-error B2: an operation cannot forget which key it has
const widened: Operation<symbol, string, number> = left;
// @ts-expect-error B2: nor claim that it may have another
const either: Operation<typeof Left | typeof Right, string, number> = left;
// @ts-expect-error nor take fewer inputs than its requests may hold
const narrowed: Operation<typeof Left, "tea", number> = left;
// @ts-expect-error nor promise answers that its requests cannot take
const loosened: Operation<typeof Left, string, number | string> = left;

declare const wideKey: Operation<symbol, string, number>;
declare const twoKeys: Operation<typeof Left | typeof Right, string, number>;
const one = () => succeed(1);
const clause = () => ({ answer: one, result: (value: number) => value });
// @ts-expect-error B2: handling a wide key removes unrelated operations
pipe(right("x"), handle(wideKey, one));
// @ts-expect-error B2: so does a union of keys
pipe(right("x"), handle(twoKeys, one));
// @ts-expect-error B2: the same for handleWith
pipe(right("x"), handleWith(wideKey, clause));
const closed: Program<number, never> = pipe(right("x"), handle(right, one));
type Open = Request<typeof Right, string, number>;
const open: Program<number, Open> = pipe(right("x"), handle(left, one));

// F23. A type that is neither a union nor all of string can still be wide.
declare const pattern: `Read:${string}`;
declare const numbered: `${number}`;
declare const upper: Uppercase<string>;
declare const branded: string & { readonly brand: "Id" };
declare const anything: any;
declare const failing: <T>(tag: T) => Program<number, Failure<{ _tag: T }>>;
// @ts-expect-error a pattern stands for many tags
pipe(failing(pattern), catchTag(pattern, one));
// @ts-expect-error so does a pattern of numbers
pipe(failing(numbered), catchTag(numbered, one));
// @ts-expect-error and all strings in upper case
pipe(failing(upper), catchTag(upper, one));
// @ts-expect-error and a branded string
pipe(failing(branded), catchTag(branded, one));
// @ts-expect-error and any
pipe(failing(anything), catchTag(anything, one));
const inGeneric = <T extends "A" | "B">(tag: T) =>
  // @ts-expect-error a type parameter may turn out to be a union
  pipe(failing(tag), catchTag(tag, one));

// F19. An open is one step. A longer program would run between it and its scope.
const twoSteps = gen(function* () {
  yield* sync(() => 1);
  return yield* sync(() => 2);
});
// @ts-expect-error this program is not one step
acquireRelease(twoSteps, () => succeed(0));
acquireRelease(
  sync(() => 1),
  () => succeed(0),
);
