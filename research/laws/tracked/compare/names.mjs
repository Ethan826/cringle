// Names for errors and exits, as Export.lean writes them.
import { isDefect, isDone } from "../../../../sketch/tracked/exit.ts";
import { CleanupError } from "../../../../sketch/tracked/exits.ts";
import { isFailure } from "../../../../sketch/tracked/signals.ts";

export const nameOf = error => {
  if (error instanceof CleanupError)
    return `cleanup(${error.value ?? 0};${error.errors.map(nameOf).join()})`;
  if (/^Stop during cleanup/.test(error.message)) return "stop in cleanup";
  if (/^Unexpected request/.test(error.message)) return "refused";
  if (/^A closing finally ended early/.test(error.message))
    return "ended early";
  // The model has one error for a missing handler and for a missing scope.
  if (/^No (handler for|scope around) (a|the) request/.test(error.message))
    return "unhandled";
  return error.message;
};
const codes = {
  abort: 901,
  "stop in cleanup": 904,
  refused: 905,
  "ended early": 906,
  unhandled: 907,
};
// The number that errorNo of Small.lean gives an error.
export const codeOf = error => {
  if (error instanceof CleanupError)
    return 1000 + 10 * (error.value ?? 0) + error.errors.length;
  const name = nameOf(error);
  return codes[name] ?? Number(name.slice(1));
};
export const nameOfExit = exit => {
  if (isDone(exit)) return `Done ${exit.value ?? 0}`;
  if (isFailure(exit)) return `Failure ${exit.error.n}`;
  return isDefect(exit) ? `Defect ${nameOf(exit.error)}` : "Cancelled";
};
