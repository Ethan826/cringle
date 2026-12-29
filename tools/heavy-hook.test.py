"""Tests tools/heavy-hook.py: which commands it refuses on a Mac, and which it lets through."""
import importlib.util, json, os, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(here)
hook = os.path.join(here, "heavy-hook.py")
spec = importlib.util.spec_from_file_location("heavy_hook", hook)
heavy = importlib.util.module_from_spec(spec); spec.loader.exec_module(heavy)
box = tempfile.TemporaryDirectory(); bad = 0
def script(name, text):
    path = os.path.join(box.name, name); open(path, "w").write(text); return path
def check(ok, what):
    global bad; bad += not ok; print("ok " if ok else "BAD", what)
def want(refused, *commands):
    for c in commands: check((heavy.reason(c, root) is not None) == refused, f"{'refuses' if refused else 'allows'} {c[:90]!r}")

T = "research/laws/tracked"
# Lean, however it is started
want(True, "lean -o x.olean Step.lean", "cd a && lean Step.lean", "LEAN_PATH=b lean Step.lean", "time lean X.lean",
  "lake build", "leanc -O2 -o a a.c", "~/.elan/bin/lean X.lean", "for m in A B; do lean $m.lean; done",
  "( cd attack && lean Attack.lean ) &", "if lean X.lean; then echo y; fi", "x=$(lean X.lean)", "nohup nice -n 10 lean X.lean",
  "ls *.lean | xargs -n 1 lean", "sh -c 'lean X.lean'", 'bash -c "cd a; lean X.lean"', "env A=b lean X.lean", "elan run stable lean X.lean")
# the project's own scripts
want(True, f"sh {T}/build.sh", f"cd {T} && sh build.sh", f"cd {T}\nsh mutants.sh mutants.txt", f"sh {T}/run.sh 3 wide",
  f"sh {T}/searches.sh", f"sh {T}/compare/compare.sh", "sh research/laws/check.sh", "bun tools/lean-parts.mjs run searches",
  "bun tools/search-parts.mjs run wide", "bun sketch/tracked/search/search.mjs wide 4", "node sketch/tracked/search/search.mjs random 5000",
  "bun sketch/tracked/search/laws.mjs", "bun sketch/tracked/search/handler-types.mjs", "bun run check", "bun run verify",
  "bun run proofs --compare", "bun run search", "bun run search:full", "npm run verify", "N=1 bun run --silent check")
# a script of an agent's own, and code on standard input
want(True, "sh " + script("mk.sh", "cd x\nlean -o a A.lean\n"), "zsh ./" + os.path.relpath(script("s.sh", "for s in 1; do bun a/search/search.mjs $s; done\n"), root),
  "python3 -I " + script("p.py", "import subprocess\nsubprocess.run(['lean', 'A.lean'])\n") + " control",
  "python3 - <<'P'\nimport subprocess\nsubprocess.run([\"lean\", \"A.lean\"])\nP", "sh <<E\nlean A.lean\nE",
  "chmod +x a; " + script("own.sh", "#!/bin/sh\nsh mutants.sh\n"))
# a script that the same command writes first
want(True, "cat > /nowhere/w.sh <<'E'\nlean A.lean\nE\nsh /nowhere/w.sh", "cat > $T/w.sh <<'E'\nlean A.lean\nE\nx=1; sh $T/w.sh a &",
  "cat > $T/w.py <<'E'\nimport subprocess\nsubprocess.run(['lean', 'A'])\nE\npython3 $T/w.py")
want(False, "cat > a.sh <<'E'\nlean A.lean\nE\ncat > b.sh <<'E'\necho\nE\nsh b.sh")
# a function of the command, and a path in a variable
want(True, 'r() { n=$1; shift; "$@" > $n.txt; }; r check bun run check & wait', 'run() {\n"$@"\n}\nrun wide bun sketch/tracked/search/search.mjs wide 4 &',
  "T=research/laws/tracked; time sh $T/build.sh 2>&1", "T=research/laws; cd ${T}/tracked && sh build.sh", "A=lean; $A X.lean")
want(True, 'lane() { for c in "$@"; do sh -c "$c"; done }; lane b "bun run types" "bun run types && bun run search" &')
want(False, script("notes.md", "lean A.lean\n"))
want(False, 'say() { echo "$1"; }; say "bun run types" "all done"')
want(False, 'r() { "$@"; }; r types bun run types & r t bun test ./a.mjs', "T=research/laws/tracked; cat $T/build.sh", "T=docs; sh $T/none.sh", "r check bun")
# quick work, and commands that only mention the heavy ones
want(False, "lean --version", "elan show", "ls research/laws/tracked/*.lean", "grep -rn lean docs", "cat build.sh", "git commit -m 'run lean X.lean'",
  "git commit -F - <<'E'\nlean X.lean\nE", "cat > x.sh <<'E'\nlean X.lean\nE", "echo 'sh build.sh'", "grep -n 'bun run check' package.json", "which lean",
  "git diff lean.yml", "gh run list --workflow lean.yml", "gh workflow run search.yml", "ps -A | grep lean", "pgrep -fl lean", "bun tools/lean-parts.mjs join x",
  "bun run types", "bun run gates", "bun tools/prose.mjs", "bun test ./sketch/tracked/closing.mjs", "node --test sketch/tracked/closing.mjs",
  "bun test ./sketch/tracked/search/invariants.test.mjs", "bun sketch/tracked/tracked.mjs", "sh " + script("ok.sh", "echo lean\n"), "sh missing.sh", "", "python3 tools/heavy-hook.test.py")

def run(text): return subprocess.run([sys.executable, hook], input=text, capture_output=True, text=True)
call = lambda c: json.dumps({"cwd": root, "tool_input": {"command": c}})
mac = sys.platform == "darwin"; refused = run(call("lean X.lean"))
check(refused.returncode == (2 if mac else 0), "the hook itself refuses on a Mac, and nowhere else")
check(not mac or "GitHub" in refused.stderr, "the refusal says where to run it"); check(run(call("git status")).returncode == 0, "it lets git status through")
unread = run("not json"); check(unread.returncode == 0 and "cannot read" in unread.stderr, "it says so if it cannot read the call")
wired = json.load(open(os.path.join(root, ".claude/settings.json")))["hooks"]["PreToolUse"]
check(any("tools/heavy-hook.py" in h["command"] for m in wired if m["matcher"] == "Bash" for h in m["hooks"]), "the settings run it before each Bash command")
print("failures", bad); sys.exit(bad > 0)
