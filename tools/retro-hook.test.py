"""Runs tools/retro-hook.py in throwaway repositories, and deletes them at the end."""
import atexit, json, os, re, shutil, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__)); box = os.path.realpath(tempfile.mkdtemp())
atexit.register(shutil.rmtree, box)
main, tree, other = (os.path.join(box, n) for n in ("main", "tree b", "other"))
def git(d, *a): return subprocess.run(["git", "-C", d, *a], check=True, capture_output=True, text=True).stdout
for d in (main, other):
    os.mkdir(d); git(d, "init", "-q"); git(d, "config", "user.name", "t"); git(d, "config", "user.email", "t@example.com")
    open(d + "/a", "w").write("a\n"); open(d + "/.gitignore", "w").write(".superpowers/\n"); git(d, "add", "-A"); git(d, "commit", "-qm", "s")
git(main, "worktree", "add", "-q", "-b", "b", tree)
os.mkdir(main + "/tools"); hook = shutil.copy(here + "/retro-hook.py", main + "/tools/")
for d in (main, tree, other): open(d + "/a", "a").write(d + "\n")
bad = 0
def run(c, cwd=main, raw=None):
    p = subprocess.run([sys.executable, hook], input=raw or json.dumps({"cwd": cwd, "tool_input": {"command": c}}), capture_output=True, text=True)
    m = re.search(r"\S+/retrospectives/\w+\.txt", p.stderr); return p.returncode, m and m[0], p.stderr
def want(code, c, **k):
    global bad; got = run(c, **k); ok = got[0] == code; bad += not ok; print("ok " if ok else "BAD", got[0], repr(c)[:80]); return got
m = want(2, "git commit -m x")[1]
for c in ('git add a && git commit -qm "x y"', "git commit -F - <<'E'\nmsg\nE", "cat > f <<'E'\ntext\nE\ngit commit -m x"): want(2, c)
for c in ("git status", "git log --grep=commit", "echo 'then git commit again'", "cat > r <<'E'\nI ran git commit early\nE"): want(0, c)
t = {want(2, c)[1] for c in (f'git -C "{tree}" commit -m x', f"cd '{tree}' && git commit -m x", f'cd "{tree}"\ngit add a\ngit commit -m x')}
bad += len(t) != 1 or m in t; print("ok " if len(t) == 1 and m not in t else "BAD", "one record for the worktree, another for main")
want(0, f"git -C {other} commit -m x"); want(0, "git commit -m x", cwd=other); want(0, "", raw="not json")
os.makedirs(os.path.dirname(m), exist_ok=True)
def code(p):
    c = re.search(r"code: (\w{8,})", p[2]); return c and c[1]
def check(ok, what):
    global bad; bad += not ok; print("ok " if ok else "BAD", what)
def record(path, text): open(path, "w").write(text)
shutil.rmtree(os.path.dirname(m)); os.makedirs(os.path.dirname(m))
record(m, "written before the hook asked"); first = want(2, "git commit -m x"); mine = code(first)
check(mine, "the refusal gives a code"); check("humanized-prose-review" in first[2], "the refusal asks who reviewed new prose"); check("lacks the code" in first[2], "a record without the code is named as such")
check(code(want(2, "git commit -m x")) == mine, "a second refusal of the same changes gives the same code")
theirs = want(2, f'git -C "{tree}" commit -m x'); check(code(theirs) and code(theirs) != mine, "other changes get another code")
check("lacks the code" not in theirs[2], "no record, so none is said to lack the code")
record(m, " \n"); want(2, "git commit -m x"); record(m, f"text {code(theirs)}"); want(2, "git commit -m x")
record(m, f"{mine}\n"); check("has only the code" in want(2, "git commit -m x")[2], "the code alone is not a record")
record(m, f"{mine}\ntext"); want(0, "git commit -m x"); want(2, f'git -C "{tree}" commit -m x')
before = git(main, "count-objects"); git(main, "add", "a"); want(0, "git commit -m x"); open(main + "/a", "a").write("more\n")
n = git(main, "count-objects"); check(code(want(2, "git commit -m x")) not in (None, mine), "changed files get a new code"); ok = git(main, "count-objects") == n; bad += not ok; print("ok " if ok else "BAD", "the hook leaves no objects behind")
lost = want(2, "git commit -m x", cwd=box); check("own error" in lost[2], "an error after a commit is recognized refuses it")
want(0, "git status", cwd=box)
print("failures", bad); sys.exit(bad > 0)
