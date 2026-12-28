// Programs from the review that must not compile. Removing an effect needs
// evidence that the handler covers all of it.
import { pipe } from "../do/pipe.ts";
import type { Failure } from "../do/result.ts";
import { handle, handleWith, operation, type Operation } from "./handler.ts";
import { succeed, type Program } from "./program.ts";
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
