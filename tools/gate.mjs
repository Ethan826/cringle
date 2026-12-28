// What the gates in this folder share: the files that they read, the result
// that they give and the way that they run as a command. A gate is a function
// of its folders, so a test can call it without starting a process.
import { readdirSync, statSync } from "node:fs";
import { join } from "node:path";

const isFolder = path =>
  statSync(path, { throwIfNoEntry: false })?.isDirectory();
/** The checked files in a folder and below it, and why it has none. */
const filesIn = isChecked => folder => {
  if (!isFolder(folder))
    return { files: [], failures: [`${folder} is not a folder`] };
  const files = readdirSync(folder, { recursive: true, withFileTypes: true })
    .filter(entry => entry.isFile() && isChecked(entry.name))
    .map(entry => join(entry.parentPath, entry.name));
  const failures =
    files.length === 0 ? [`${folder} has no files to check`] : [];
  return { files, failures };
};
/** The checked files of all the folders. A gate needs at least one folder. */
export const filesInEach = (folders, isChecked) => {
  const each = folders.map(filesIn(isChecked));
  const unnamed = folders.length === 0 ? ["name at least one folder"] : [];
  return {
    files: each.flatMap(({ files }) => files),
    failures: [...unnamed, ...each.flatMap(({ failures }) => failures)],
  };
};

/** The exit code and output of a gate. It passes when nothing failed. */
export const resultOf = (gate, failures, summary) =>
  failures.length === 0
    ? { status: 0, stdout: `${gate}: ${summary}\n`, stderr: "" }
    : {
        status: 1,
        stdout: "",
        stderr: failures.map(line => `${gate}: FAIL: ${line}\n`).join(""),
      };

/** Checks the folders that the command line names, and reports the result. */
export const runAsCommand = check => {
  const { status, stdout, stderr } = check(process.argv.slice(2));
  process.stdout.write(stdout);
  process.stderr.write(stderr);
  process.exitCode = status;
};
