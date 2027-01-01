/**
 * The error for a subject that is neither case of its type. TypeScript refuses
 * such a call, and `subject` has the type `never` to show that no case is left.
 */
export const wrongSubject = (name: string, kind: string, _: unknown): never => {
  throw new TypeError(
    `${name} needs ${kind}, made by this library, as its subject. A function `
      + `such as Array.from passes an index after each item, so give it a `
      + `function of your own that calls ${name}.`,
  );
};

/**
 * Throws unless `callback` is a function. TypeScript refuses such a call. It
 * comes from untyped code, for example from `map(option, change)`.
 */
export const needFunction = (name: string, callback: unknown): void => {
  if (typeof callback !== "function")
    throw new TypeError(
      `${name} needs a function. Call ${name}(callback)(subject).`,
    );
};

/**
 * Throws if the subject is missing. Reading the tag of `undefined` or `null`
 * would throw too, and that error would not name the function.
 */
export const needSubject = (
  name: string,
  kind: string,
  subject: unknown,
): void => {
  if (subject === undefined || subject === null)
    wrongSubject(name, kind, subject);
};

/**
 * The case of `match` that fits the subject. Throws if it is not a function.
 * Only that case is read.
 */
export const needCase = <F>(name: string, field: string, given: F): F => {
  if (typeof given !== "function")
    throw new TypeError(`${name} needs a function as ${field}.`);
  return given;
};

/** Throws if `match` gets no cases. It reads none of them. */
export const needCases = (name: string, cases: unknown): void => {
  if (cases === undefined || cases === null)
    throw new TypeError(
      `${name} needs an object with a function for each case.`,
    );
};
