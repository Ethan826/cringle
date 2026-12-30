#!/bin/sh
# Compares the prototype with the model on every line of comparisons.txt:
# sh compare/compare.sh. Each line has the number of runs, the size and the
# grammar. It compiles the model once. An argument names another list.
set -eu
CDPATH= cd -- "$(dirname -- "$0")"
list=${1:-comparisons.txt}
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/cringle-compare.XXXXXXXXXX")
trap 'rm -rf -- "$build_dir"' 0
export LEAN_PATH="$build_dir"
(
  cd ..
  for module in Program Machine Step Reading Announce Meaning ClaimOfMeaning ClaimOfWorld Ending Claims ClaimsOfExits Small Search; do
    lean -DwarningAsError=true -o "$build_dir/$module.olean" -c "$build_dir/$module.c" "$module.lean"
  done
)
lean -DwarningAsError=true -o "$build_dir/Export.olean" -c "$build_dir/Export.c" Export.lean
leanc -O2 -o "$build_dir/export" "$build_dir"/*.c
failed=0
while IFS='|' read -r _ size_and_grammar; do
  # The size and the grammar are two arguments.
  # shellcheck disable=SC2086
  "$build_dir/export" $size_and_grammar > "$build_dir/runs.jsonl"
  node compare.mjs "$size_and_grammar" < "$build_dir/runs.jsonl" || failed=1
done < "$list"
exit "$failed"
