/**
 * Throws the error for a subject that is neither case of its type. The
 * compiler refuses such a call, so the subject comes from untyped code or
 * through `any`. `subject` has the type `never`, so a caller compiles only
 * once it has ruled out every case.
 */
export const wrongSubject = (
  name: string,
  kind: string,
  subject: never,
): never => {
  throw new TypeError(
    `${name} needs ${kind} as its subject, and got ${typeof subject}.`,
  );
};

/**
 * Throws unless `callback` is a function. The compiler refuses such a call,
 * so it comes from untyped code, for example from the direct call
 * `map(option, change)`, which this library does not have.
 */
export const needFunction = (name: string, callback: unknown): void => {
  if (typeof callback !== "function")
    throw new TypeError(
      `${name} needs a function as its callback. `
        + `Call ${name}(callback)(subject).`,
    );
};

/**
 * Throws if the subject is `undefined` or `null`. Reading the tag of either
 * would throw too, but that error would not name the function.
 */
export const needSubject = (
  name: string,
  kind: string,
  subject: unknown,
): void => {
  if (subject === undefined || subject === null)
    throw new TypeError(
      `${name} needs ${kind} as its subject, and got ${String(subject)}.`,
    );
};

/**
 * Throws unless the case of `match` that fits the subject is a function. The
 * caller then calls that case as a method of the cases, and reads no other.
 */
export const needCase = (name: string, field: string, given: unknown): void => {
  if (typeof given !== "function")
    throw new TypeError(`${name} needs a function as ${field}.`);
};

/**
 * The input type of the callback `G`. For a choice between two callbacks it
 * is the intersection of their inputs, so a step that takes this type takes
 * only a value that both callbacks accept.
 */
export type InputOf<G> = [G] extends [(value: infer A) => unknown] ? A : never;

/** Throws if `match` gets no object of cases. It reads none of the cases. */
export const needCases = (name: string, cases: unknown): void => {
  if (cases === undefined || cases === null)
    throw new TypeError(
      `${name} needs an object with a function for each case.`,
    );
};
