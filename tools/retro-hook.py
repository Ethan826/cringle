#!/usr/bin/env python3
"""PreToolUse hook on Bash: refuse `git commit` in any worktree of this repository until a
retrospective exists for exactly these changes, with the code that the refusal gave. The code is
made at the first refusal, so nobody can write the retrospective before the questions are asked.
Adapted from the trial hook of the Skills project (retro-hook.py, 2026-12-27), with three changes:
records go to .superpowers/retrospectives as .txt files; once the hook has recognized a commit, an
error of its own refuses that commit; and the questions ask who reviewed new prose. Every command
that is not a commit is allowed.
Blind spots: aliases, scripts and `bash -c` that commit, `git merge` and `git rebase`, a second
commit in one command, a directory it cannot read from the command, agents that do not run Claude
Code hooks, a code that somebody gets by running this file without a commit, prose that the agent
wrongly calls reviewed, and whether the agent really looked. Turn it off in .claude/settings.json.
Tests: retro-hook.test.py beside this file.
"""
import json, os, re, secrets, subprocess, sys, tempfile

PASSAGE = ("If aversion is present in him, he knows 'there is aversion in me'; if aversion is not "
  "present in him, he knows 'there is no aversion in me'; and he knows how unarisen aversion can "
  "arise, how arisen aversion can be removed, and how a future arising of the removed aversion can "
  "be prevented.")
TEXT = """Not committed yet. First, a retrospective on this piece of work.

"{passage}" (Satipatthana Sutta, tr. Analayo)

Read it with a failure of your own in place of aversion. Look at how you did this work, from its start, and at what your instructions made likely to go wrong, whether or not it did go wrong. The steps that your log or this session records as done are yours: if one of them went wrong, the failure is in you, and you say so as your own act.

NASA's Aviation Safety Reporting System asks for "what you believe really caused the problem, and what can be done to prevent a recurrence", and gives these topics: how the problem arose, how it was discovered, contributing factors, perceptions, judgments, decisions, actions or inactions. Discuss those that are relevant. As there, a report is not held against you, and a problem that did no harm is worth reporting: if you avoided it by luck, or by a step that nothing told you to take, the next agent may not.

Tell what would change how the next piece of work is done, and what should change (an instruction, a skill, a brief, a habit) to prevent it. Leave out slips that would change nothing, and faults that nobody had reason to suspect. If nothing is left, then "There weren't any significant failure risks that I avoided, and I see no significant process failures" is a full answer, and the whole of it.

If these changes contain new prose that other people will read, say who reviewed it with the humanized-prose-review skill and how the review ended. The summary line of its linter does not count as a review. If nobody reviewed it, say that, and tell your human partner.

If a significant failure is present in you and your human partner has not heard of it, write the retrospective but do not commit: tell them and talk about it. Propose a change to an instruction or a skill; do not make it.

Write the retrospective to {path} in a step of its own, with this on its first line:

code: {code}

The code is given only when a commit is stopped, and only for these changes. Put the retrospective in your final answer too, and then, unless you are holding it, run the commit again."""

STORE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), ".superpowers", "retrospectives")
WORD = r"""("[^"]*"|'[^']*'|[^\s;&|]+)"""


def git(where, *args, env=None):
    done = subprocess.run(["git", "-C", where, *args], capture_output=True, text=True, check=True, env=env)
    return done.stdout.strip()


def common(where):
    return os.path.realpath(git(where, "rev-parse", "--path-format=absolute", "--git-common-dir"))


def bare(command):
    """The command without heredoc bodies and quoted text, where `git commit` is only words."""
    command = re.sub(r"<<-?\s*(['\"]?)(\w+)\1(.*?)\n.*?\n\s*\2(?=\n|$)", r"\3", command, flags=re.S)
    return re.sub(r"'[^']*'|\"(?:\\.|[^\"\\])*\"", "Q", command)


def place(command, cwd):
    """The directory of the commit: the last `cd` before it, then `git -C`."""
    where = cwd
    commit = re.search(r"\bgit\b((?:\s+-C\s+" + WORD + r"|\s+-c\s+" + WORD + r")*)\s+commit\b", command)
    before = command[:commit.start()] if commit else command
    moves = re.findall(r"(?:^|[;&|\n(])\s*cd\s+" + WORD, before)
    moves += re.findall(r"-C\s+" + WORD, commit.group(1)) if commit else []
    for move in moves:
        path = os.path.expanduser(os.path.expandvars(move.strip("\"'")))
        there = os.path.join(where, path)
        where = there if os.path.isdir(there) else where
    return where


def fingerprint(top):
    """The tree of everything a commit here could hold, written to a throwaway object store."""
    with tempfile.TemporaryDirectory() as box:
        env = {**os.environ, "GIT_INDEX_FILE": os.path.join(box, "index"), "GIT_OBJECT_DIRECTORY": box,
               "GIT_ALTERNATE_OBJECT_DIRECTORIES": os.path.join(common(top), "objects")}
        git(top, "read-tree", "HEAD", env=env)
        git(top, "add", "-A", env=env)
        return git(top, "write-tree", env=env)[:12]


def issued(name):
    """The code for these changes: made at the first refusal, and the same at every later one."""
    path = os.path.join(STORE, ".codes", name)
    if not os.path.isfile(path):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w") as out:
            out.write(secrets.token_hex(4))
    return open(path).read()


def fault(path, code):
    """What is wrong with the record at `path`, or None if it may pass. "" means that there is none."""
    text = open(path).read() if os.path.isfile(path) else ""
    if not text.strip():
        return ""
    if code not in text:
        return "The retrospective at that path lacks the code, so it was not written in answer to these questions.\n\n"
    rest = text.replace(code, "").replace("code:", "")
    return None if rest.strip() else "The retrospective at that path has only the code.\n\n"


def commits(command):
    return re.search(r"\bgit\b[^|;&\n]*\scommit\b", bare(command)) is not None


def judge(command, call):
    top = git(place(command, call.get("cwd") or "."), "rev-parse", "--show-toplevel")
    if common(top) != common(os.path.dirname(os.path.abspath(__file__))):
        return 0
    name = fingerprint(top)
    path, code = os.path.join(STORE, name + ".txt"), issued(name)
    wrong = fault(path, code)
    if wrong is None:
        return 0
    print(wrong + TEXT.format(passage=PASSAGE, path=path, code=code), file=sys.stderr)
    return 2


def main():
    try:
        call = json.load(sys.stdin)
        command = call.get("tool_input", {}).get("command", "")
        found = commits(command)
    except Exception as error:
        print(f"retro-hook: allowed, because it cannot read the call: {error}", file=sys.stderr)
        return 0
    if not found:
        return 0
    try:
        return judge(command, call)
    except Exception as error:
        print(f"retro-hook: commit refused, because of the hook's own error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
