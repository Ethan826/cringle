#!/bin/sh
# Breaks one rule of the machine at a time, or puts back a wording of a claim that was
# false, and runs the search. Exactly the claims that the line names must reject it.
# A mutant is one line of mutants.txt: FILE|OLD|NEW|CASE|CLAIMS|SIZE|GRAMMAR,
# where the last two may be left out. GRAMMAR may hold the other arguments of a random
# search, such as `values 4 77`. `sh mutants.sh FILE` reads the lines of a file.
# FILE, OLD and NEW may be lists with %% between the items. Then the line makes each of
# these changes, so it can plant one mistake in Step.lean and in the reader of C0. C0
# cannot see such a mistake, and another claim has to.
set -eu
lines=${1:-}
case $lines in '' | /*) ;; *) lines=$(pwd)/$lines ;; esac
CDPATH= cd -- "$(dirname -- "$0")"
failed=0
count=0
while IFS='|' read -r file old new name claims size grammar; do
  count=$((count + 1))
  copy=$(mktemp -d "${TMPDIR:-/tmp}/cringle-mutant.XXXXXXXXXX")
  cp ./*.lean run.sh ../lean-toolchain "$copy"
  FILES=$file OLD=$old NEW=$new python3 -I - "$copy" <<'P'
import os, sys
files = os.environ["FILES"].split("%%")
olds, news = (os.environ[name].replace("~", "|").replace("\\n", "\n").split("%%")
              for name in ("OLD", "NEW"))
assert len(files) == len(olds) == len(news), "FILE, OLD and NEW differ in length"
for file, old, new in zip(files, olds, news):
    path = os.path.join(sys.argv[1], file)
    text = open(path).read()
    assert text.count(old) == 1, f"{text.count(old)} matches of {old!r} in {file}"
    open(path, "w").write(text.replace(old, new))
P
  # The arguments of a search hold no quotes, so the grammar may split into words.
  STRICT=false sh "$copy/run.sh" "${size:-3}" ${grammar:-wide} >"$copy/out" 2>&1 || true
  result=$(grep 'faults \[' "$copy/out" || true)
  found=$(printf '%s' "$result" | sed 's/.*\[\(.*\)\]/\1/' | tr -d ' ' | tr ',' '\n' | sort | paste -sd, -)
  if [ -z "$result" ]; then
    printf 'BROKEN    %s\n' "$name"; head -5 "$copy/out"; failed=1
  elif [ "${found:-NONE}" = "$claims" ]; then
    printf 'as named  %s: %s\n' "$name" "$result"
  else
    printf 'WRONG     %s: wanted %s, %s\n' "$name" "$claims" "$result"; failed=1
  fi
  rm -rf -- "$copy"
done <"${lines:-mutants.txt}"
printf '%s mutants\n' "$count"
[ "$count" -gt 0 ] || failed=1
exit "$failed"
