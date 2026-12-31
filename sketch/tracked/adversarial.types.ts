// Programs from the review that must not compile. Removing an effect needs
// evidence that the handler covers all of it.
import { pipe } from "../do/pipe.ts";
import type { Failure } from "../do/result.ts";
import { handle, handleWith, operation, type Operation } from "./handler.ts";
import { acquireRelease, sync, type IO, type Step } from "./effects.ts";
import { gen, succeed, type Program } from "./program.ts";
import * as Recover from "./recover.ts";
import { catchTag } from "./recover.ts";
import type { Request } from "./signals.ts";

type A = { readonly _tag: "A"; readonly a: number };
type B = { readonly _tag: "B" };
declare const risky: Program<number, Failure<A | B>>;
declare const dynamicTag: "A" | "B";
declare const wideTag: string;
declare const loose: Program<number, Failure<{ readonly _tag: string }>>;
declare const paired: Program<number, Failure<{ readonly _tag: "A" | "B" }>>;

const one = () => succeed(1);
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
// @ts-expect-error an error whose own tag is a union cannot be told apart
pipe(paired, catchTag("A", one));

const make = operation<string, number>();
const left = make("left");
const right = make("right");
// @ts-expect-error B2: an operation cannot forget which key it has
const widened: Operation<string, string, number> = left;
// @ts-expect-error B2: nor claim that it may have another
const either: Operation<"left" | "right", string, number> = left;
// @ts-expect-error nor take fewer inputs than its requests may hold
const narrowed: Operation<"left", "tea", number> = left;
// @ts-expect-error nor promise answers that its requests cannot take
const loosened: Operation<"left", string, number | string> = left;

declare const wideKey: Operation<string, string, number>;
declare const twoKeys: Operation<"left" | "right", string, number>;
const clause = () => ({ answer: one, result: (value: number) => value });
// @ts-expect-error B2: handling a wide key removes unrelated operations
pipe(right("x"), handle(wideKey, one));
// @ts-expect-error B2: so does a union of keys
pipe(right("x"), handle(twoKeys, one));
// @ts-expect-error B2: the same for handleWith
pipe(right("x"), handleWith(wideKey, clause));
const closed: Program<number, never> = pipe(right("x"), handle(right, one));
type Open = Request<"right", string, number>;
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

// F25. A number may enter a numeric enum member, so only strings are tags.
declare enum Code {
  Read = 1,
  Write = 2,
}
declare const code: Code.Read;
// @ts-expect-error an enum member of a number is not evidence of its value
pipe(failing(code), catchTag(code, one));
declare const digit: 1;
// @ts-expect-error nor is any number a tag
pipe(failing(digit), catchTag(digit, one));

// F27. A value of an untagged type may have a tag that its type does not show.
type Missing = { readonly _tag: "Missing"; readonly path: string };
type Untagged = { readonly message: string };
declare const mixed: Program<number, Failure<Missing | Untagged>>;
declare const apart: Program<number, Failure<Missing> | Failure<Untagged>>;
declare const optional: Program<
  number,
  Failure<Missing | { readonly _tag?: "Other" }>
>;
declare const unknownError: Program<number, Failure<unknown>>;
// @ts-expect-error one member has no tag
pipe(mixed, catchTag("Missing", one));
// @ts-expect-error the same with two failures in the list
pipe(apart, catchTag("Missing", one));
// @ts-expect-error the tag may be missing
pipe(optional, catchTag("Missing", one));
// @ts-expect-error nothing is known about the error
pipe(unknownError, catchTag("Missing", one));
// catch gives the callback every error and removes them all.
const any: Program<number | string, never> = pipe(
  mixed,
  Recover.catch(error => {
    const seen: Missing | Untagged = error;
    return succeed("path" in seen ? seen.path : seen.message);
  }),
);

// F28. Only the library makes steps.
const genuine = sync(() => 1);
// @ts-expect-error a copy with its own parts is not a step
const imitation: Step<number, IO> = { ...genuine, taking: () => genuine };
// @ts-expect-error nor is a plain copy
const copy: Step<number, IO> = { ...genuine };

// F33. One declaration of a unique symbol can make many symbols.
const factory = () => {
  const key: unique symbol = Symbol("channel");
  // @ts-expect-error a symbol cannot be a key
  return make(key);
};
declare const chosen: "left" | "right";
declare const free: string;
// @ts-expect-error a key chosen at run time is not one key
make(chosen);
// @ts-expect-error nor is any string
make(free);
const generic = <K extends string>(key: K) =>
  // @ts-expect-error nor is a type parameter, which may be a union
  make(key);

// Rule 10: a handler removes only requests with exactly its types. Before this,
// a narrower input or a wider answer was enough.
const exact = operation<string, number>()("exact");
const narrower = operation<"tea", number>()("exact");
const wider = operation<string, number | string>()("exact");
const answerExact = handle(exact, () => succeed(1));
export const handledExact: Program<number, never> = answerExact(exact("tea"));
// @ts-expect-error an operation with a narrower input is another one
export const leftNarrower: Program<number, never> = answerExact(
  narrower("tea"),
);
// @ts-expect-error an operation with a wider answer is another one
export const leftWider: Program<number | string, never> = answerExact(
  wider("tea"),
);
// Only the library makes an operation. This wrapper lacks what identifies it.
const bare = Object.assign((input: string) => exact(input), { key: exact.key });
// @ts-expect-error a function with a key is not an operation
export const pretended: Operation<"exact", string, number> = bare;
const whole = Object.assign((input: string) => exact(input), exact);
export const wrapped: Operation<"exact", string, number> = whole;
