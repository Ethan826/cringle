// Prints the type of each constant and each diagnostic of the cases, and fails if they differ from expected.txt.
// Usage, from the folder that holds `src`: node cases/run.mjs [--write]
import ts from "typescript";
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
const expected = new URL("./expected.txt", import.meta.url);
const lines = [];
const print = line => lines.push(line);
const dir = new URL("./cases/", import.meta.url).pathname;
const { options } = ts.convertCompilerOptionsFromJson(
  JSON.parse(
    readFileSync(new URL("../src/tsconfig.json", import.meta.url), "utf8"),
  ).compilerOptions,
  dir,
);
const files = readdirSync(dir)
  .filter(f => f.endsWith(".ts"))
  .sort()
  .map(f => dir + f);
const p = ts.createProgram(files, options),
  c = p.getTypeChecker();
for (const f of files) {
  const s = p.getSourceFile(f);
  print("== " + f.split("/").pop());
  for (const st of s.statements)
    if (ts.isVariableStatement(st))
      for (const d of st.declarationList.declarations)
        if (ts.isIdentifier(d.name))
          print(
            `  ${d.name.text}: ${c.typeToString(c.getTypeAtLocation(d.name), undefined, ts.TypeFormatFlags.NoTruncation)}`.slice(
              0,
              330,
            ),
          );
  for (const e of p.getSemanticDiagnostics(s)) {
    const l = s.getLineAndCharacterOfPosition(e.start).line;
    print(
      `  !! L${l + 1} TS${e.code} ${s.text.split("\n")[l].trim()}\n     ${ts.flattenDiagnosticMessageText(e.messageText, "\n").split("\n").slice(0, 5).join("\n     ").slice(0, 650)}`,
    );
  }
}
const text = `${lines.join("\n")}\n`;
if (process.argv.includes("--write")) writeFileSync(expected, text);
const isSame = readFileSync(expected, "utf8") === text;
console.log(isSame ? "cases: as expected" : text);
process.exitCode = isSame ? 0 : 1;
