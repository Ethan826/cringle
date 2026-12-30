#!/bin/sh
# Compiles the search and runs it: sh tracked/run.sh SIZE
set -eu
CDPATH= cd -- "$(dirname -- "$0")"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/cringle-search.XXXXXXXXXX")
trap 'rm -rf -- "$build_dir"' 0
export LEAN_PATH="$build_dir"
for module in Program Machine Step Reading Announce Meaning ClaimOfMeaning ClaimOfWorld Ending Claims ClaimsOfExits Small Search Random Values SearchMain; do
  lean -DwarningAsError=${STRICT:-true} -o "$build_dir/$module.olean" -c "$build_dir/$module.c" "$module.lean"
done
leanc -O2 -o "$build_dir/search" "$build_dir"/*.c
"$build_dir/search" "$@"
