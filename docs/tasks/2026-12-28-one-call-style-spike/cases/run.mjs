import ts from "typescript";
import { readFileSync, readdirSync } from "node:fs";
const root = process.argv[2] ?? ".";
const only = process.argv[3] ?? "";
const dir = new URL("./cases/", import.meta.url).pathname;
const { options } = ts.convertCompilerOptionsFromJson(
  JSON.parse(readFileSync("src/tsconfig.json", "utf8")).compilerOptions,
  dir,
);
const files = readdirSync(dir)
  .filter(f => f.endsWith(".ts") && f.includes(only))
  .map(f => dir + f);
const p = ts.createProgram(files, options),
  c = p.getTypeChecker();
for (const f of files) {
  const s = p.getSourceFile(f);
  console.log("== " + f.split("/").pop());
  for (const st of s.statements)
    if (ts.isVariableStatement(st))
      for (const d of st.declarationList.declarations)
        if (ts.isIdentifier(d.name))
          console.log(
            `  ${d.name.text}: ${c.typeToString(c.getTypeAtLocation(d.name), undefined, ts.TypeFormatFlags.NoTruncation)}`.slice(
              0,
              330,
            ),
          );
  for (const e of p.getSemanticDiagnostics(s)) {
    const l = s.getLineAndCharacterOfPosition(e.start).line;
    console.log(
      `  !! L${l + 1} TS${e.code} ${s.text.split("\n")[l].trim()}\n     ${ts.flattenDiagnosticMessageText(e.messageText, "\n").split("\n").slice(0, 5).join("\n     ").slice(0, 650)}`,
    );
  }
}
