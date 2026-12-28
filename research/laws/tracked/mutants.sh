#!/bin/sh
# Breaks one rule of the machine at a time, or puts back a wording of a claim that was
# false, and runs the search. Exactly the claims that the line names must reject it.
# A mutant is one line of mutants.txt: FILE|OLD|NEW|CASE|CLAIMS|SIZE|GRAMMAR,
# where the last two may be left out. `sh mutants.sh FILE` reads the lines of a file.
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
  OLD=$old NEW=$new python3 -I - "$copy/$file" <<'P'
import os, sys
path = sys.argv[1]
text = open(path).read()
old, new = (os.environ[name].replace("~", "|").replace("\\n", "\n") for name in ("OLD", "NEW"))
assert text.count(old) == 1, f"{text.count(old)} matches of {old!r}"
open(path, "w").write(text.replace(old, new))
P
  STRICT=false sh "$copy/run.sh" "${size:-3}" "${grammar:-wide}" >"$copy/out" 2>&1 || true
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
