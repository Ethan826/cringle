#!/bin/sh
# Compiles the search once and runs every line of searches.txt, two at a time.
# A line is PROGRAMS|ARGUMENTS. tools/lean-parts.mjs compares the number of
# programs. This script fails if a search does.
set -eu
CDPATH= cd -- "$(dirname -- "$0")"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/cringle-searches.XXXXXXXXXX")
trap 'rm -rf -- "$build_dir"' 0
export LEAN_PATH="$build_dir"
for module in Program Machine Step Reading Announce Meaning ClaimOfMeaning ClaimOfWorld Ending Claims ClaimsOfExits Small Search Random Values SearchMain; do
  lean -DwarningAsError=true -o "$build_dir/$module.olean" -c "$build_dir/$module.c" "$module.lean"
done
leanc -O2 -o "$build_dir/search" "$build_dir"/*.c
export SEARCH="$build_dir/search"
# The arguments of a search hold no quotes, so they may split into words.
cut -d '|' -f 2 searches.txt | tr '\n' '\0' | xargs -0 -n 1 -P 2 sh -c '
  result=$("$SEARCH" $1) || { printf "FAILED    %s: %s\n" "$1" "$result"; exit 1; }
  printf "searched %s: %s\n" "$1" "$result"' search
