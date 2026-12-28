import type { None } from "./option.ts";
import type { Failure } from "./result.ts";

export function* success<A>(this: {
  readonly value: A;
}): Generator<never, A, unknown> {
  return this.value;
}

// Only None or Failure can suspend a well-typed block. Successes return
// directly through yield*. No instance gets the iterator or a callback.
export function run<S extends None | Failure<unknown>, A>(
  body: () => Generator<S, A, unknown>,
): IteratorResult<S, A> {
  const iterator = body();
  const step = iterator.next();
  if (!step.done) close(iterator);
  return step;
}

// Discard the return value. A second stop during cleanup is unsupported.
// Close through enclosing finally blocks before reporting it.
function close(iterator: Generator<unknown, unknown, unknown>): void {
  let end = iterator.return(undefined);
  if (end.done) return;
  while (!end.done) end = iterator.return(undefined);
  throw Error("Cannot short-circuit during cleanup");
}
