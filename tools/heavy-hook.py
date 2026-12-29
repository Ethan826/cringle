#!/usr/bin/env python3
"""PreToolUse hook on Bash: on a Mac, refuse a Lean build, a search or a run of planted mistakes
(decisions 102 and 103). They run on GitHub, also if they are small. The hook splits a command into its
parts and looks at the program that each part starts, so a command that only mentions Lean is allowed.
It also reads a script that the command starts, and code that it gets on standard input. It follows
variables, functions and scripts that the same command sets up.
Blind spots: a compiled search, a script that builds the name of what it runs, an alias, tarlatan, a
session that was started in another folder, and agents that do not run Claude Code hooks. An edit of
this file or of .claude/settings.json turns it off. It does not add up jobs or measure the load.
It refuses too much if inline code only mentions such a command and also starts something else.
Tests: heavy-hook.test.py beside this file.
"""
import json, os, re, shlex, sys

MESSAGE = """Refused: {what} is heavy work, and Ethan wants none of it on this Mac, also if it is small (decision 102).
Run it on GitHub: push a commit to a throwaway branch `check/<name>`, if Ethan has approved that push, and read
the runs of check.yml, search.yml and lean.yml on it. Something that no workflow runs needs a workflow that Ethan
has seen. Do not start it here in another way. If it has to run here, ask Ethan."""

LEAN = {"lean", "leanc", "lake"}
SHELLS = {"sh", "bash", "zsh", "dash"}
TASKS = {"check", "verify", "proofs", "search", "search:full"}
SEARCHES = {"search.mjs", "laws.mjs", "handler-types.mjs", "recovery-types.mjs"}
KEYWORDS = {"if", "then", "do", "else", "elif", "while", "until", "!", "{"}
WRAPPERS = {"time", "exec", "command", "nohup", "nice", "env", "xargs", "caffeinate", "timeout", "sudo"}
STARTS = re.compile(r"subprocess|os\.system|child_process|spawn|Bun\.\$")
IN_CODE = re.compile(r"""['"](?:lean|leanc|lake)['"]|\b(?:mutants|searches|compare/compare|tracked/build)\.sh\b|search/search\.mjs""")
FUNCTION = re.compile(r"(?:^|[;&|\n{(])\s*(?:function\s+)?(\w+)\s*\(\)\s*\{")
HEREDOC = re.compile(r"^(.*?)<<-?\s*(['\"]?)(\w+)\2(.*?)\n(.*?)^\s*\3\s*$", re.S | re.M)


def words(command):
    """The parts of a command, each as a list of words."""
    text = re.sub(r"^\s*#.*$", "", command.replace("\\\n", " "), flags=re.M)
    lexer = shlex.shlex(text, posix=True, punctuation_chars=";&|()\n")
    lexer.whitespace, lexer.whitespace_split, lexer.commenters = " \t\r", True, ""
    try:
        tokens = list(lexer)
    except ValueError:  # a quote without its partner
        tokens = [t for t in re.split(r"([;&|()\n])|[ \t]+", text) if t]
    parts = [[]]
    for token in tokens:
        if set(token) <= set(";&|()\n"):
            parts.append([])
        else:
            parts[-1].append(token)
    return [part for part in parts if part]


def program(part):
    """A part without keywords, assignments and wrappers, so that it starts with its program."""
    wrapped = False
    while part:
        first = part[0]
        if first in KEYWORDS or re.match(r"\w+=", first):
            part = part[1:]
        elif os.path.basename(first) in WRAPPERS:
            wrapped, part = True, part[1:]
        elif wrapped and re.match(r"-|\d+[smh]?$|\{\}$", first):
            part = part[1:]
        else:
            break
    return part


class Shell:
    """What a command has set up by the time that it starts a part."""

    def __init__(self, where, depth, command):
        self.where, self.depth, self.values = where, depth, {}
        self.functions = set(FUNCTION.findall(command))
        self.written = {}

    def expand(self, word):
        known = lambda m: self.values.get(m[1] or m[2], m[0])
        return re.sub(r"\$(?:(\w+)|\{(\w+)\})", known, word)

    def path(self, word):
        return os.path.normpath(os.path.join(self.where, os.path.expanduser(self.expand(word))))

    def text(self, path):
        """A script, as this command writes it or as it is on the disk."""
        if path in self.written:
            return self.written[path]
        try:
            return open(path).read(200_000)
        except (OSError, UnicodeDecodeError):
            return None


def in_script(word, args, shell):
    """Why this script is heavy: by its name, or by what it starts."""
    path = shell.path(word)
    name = os.path.basename(path)
    if name in SEARCHES or name in {"mutants.sh", "searches.sh"}:
        return name
    if name in {"lean-parts.mjs", "search-parts.mjs"}:
        return name if args[:1] == ["run"] else None
    if "/laws/" in path and name in {"build.sh", "run.sh", "check.sh", "compare.sh", "compare.mjs"}:
        return name
    # The gates and their tests spell out heavy commands and start none.
    if os.path.dirname(path) == os.path.dirname(os.path.abspath(__file__)) or shell.depth > 2:
        return None
    text = shell.text(path)
    if text is None:
        return None
    if name.endswith((".py", ".mjs", ".js", ".ts")):
        found = in_code(text)
    else:
        found = reason(text, os.path.dirname(path), shell.depth + 1)
    return found and f"{found}, which {name} starts,"


def in_code(text):
    found = STARTS.search(text) and IN_CODE.search(text)
    return found and found[0].strip("'\"")


def in_part(part, shell):
    part = program([shell.expand(word) for word in part])
    if not part:
        return None
    name, args = os.path.basename(part[0]), part[1:]
    plain = [a for a in args if not a.startswith("-")]
    if name in LEAN:
        return None if args and set(args) <= {"--version", "-v", "--help"} else name
    if name == "elan" and args[:1] == ["run"]:
        return in_part(args[2:], shell)
    if name in shell.functions:  # it may run the words that it gets
        rest = [in_part(args[at:], shell) for at in range(len(args))]
        rest += [reason(a, shell.where, shell.depth + 1) for a in args if " " in a and shell.depth < 3]
        return next(filter(None, rest), None)
    if name in SHELLS and any(re.fullmatch(r"-\w*c", a) for a in args):
        return reason(plain[0], shell.where, shell.depth + 1) if plain else None
    if name in {"bun", "npm", "pnpm", "yarn"} and plain[:1] == ["run"]:
        if plain[1:2] and plain[1] in TASKS:
            return f"`{name} run {plain[1]}`"
        plain = plain[1:]
    elif name == "bun" and plain[:1] == ["test"] or "--test" in args:
        return None
    if name in SHELLS | {"bun", "node"} or re.match(r"python[\d.]*$", name):
        return in_script(plain[0], plain[1:], shell) if plain else None
    runs = "/" in part[0] and not name.endswith((".md", ".txt", ".lean"))
    return in_script(part[0], args, shell) if runs else None


def in_heredoc(line, body, shell):
    """What a program does with the text that it gets on standard input."""
    last = program((words(line) or [[]])[-1])
    name = os.path.basename(last[0]) if last else ""
    if len([a for a in last[1:] if a == "-" or not a.startswith("-")]) > 1:
        return None  # it runs a script, and the text is only its input
    if name in SHELLS:
        return reason(body, shell.where, shell.depth + 1)
    return in_code(body) if re.match(r"python|node|bun", name) else None


def set_up(part, shell):
    """Takes over what this part changes for the parts after it."""
    if part[0] == "cd" and len(part) > 1:
        shell.where = shell.path(part[1])
    for word in part[1:] if part[0] == "export" else part:
        name, equals, value = word.partition("=")
        if not equals or not re.fullmatch(r"\w+", name):
            break
        shell.values[name] = shell.expand(value)


def reason(command, cwd, depth=0):
    """What is heavy in this command, or None."""
    heredocs = HEREDOC.findall(command)
    command = HEREDOC.sub(r"\1\4\n", command)
    shell = Shell(cwd, depth, command)
    for line, _, _, _, body in heredocs:
        if found := in_heredoc(line, body, shell):
            return found
    for inner in re.findall(r"\"[^\"]*?\$\(([^()]*)\)|`([^`]*)`", command) if depth < 3 else []:
        if found := reason(inner[0] or inner[1], cwd, depth + 1):
            return found
    bodies = {}
    for line, _, _, rest, body in heredocs:
        if target := re.search(r">\s*(\S+)", line.rsplit("\n", 1)[-1] + rest):
            bodies[target[1].strip("\"'")] = body
    for part in words(command):
        set_up(part, shell)
        for target, body in bodies.items():
            if target in part or ">" + target in part:
                shell.written[shell.path(target)] = body
        if found := in_part(part, shell):
            return found
    return None


def main():
    try:
        call = json.load(sys.stdin)
        command = call.get("tool_input", {}).get("command", "")
    except Exception as error:
        print(f"heavy-hook: allowed, because it cannot read the call: {error}", file=sys.stderr)
        return 0
    if sys.platform != "darwin":
        return 0
    try:
        found = reason(command, call.get("cwd") or ".")
    except Exception as error:
        print(f"heavy-hook: refused, because of the hook's own error: {error}", file=sys.stderr)
        return 2
    if found:
        print(MESSAGE.format(what=found), file=sys.stderr)
    return 2 if found else 0


if __name__ == "__main__":
    sys.exit(main())
