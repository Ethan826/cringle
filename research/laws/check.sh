#!/bin/sh
set -eu

CDPATH= cd -- "$(dirname -- "$0")"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/cringle-lean.XXXXXXXXXX")
trap 'rm -rf -- "$build_dir"' 0
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build_dir"

check_module() {
  printf 'Checking %s\n' "$1"
  lean -DwarningAsError=true -o "$build_dir/${1%.lean}.olean" "$1"
}

for module in Program.lean Map.lean Do.lean SingleShot.lean Widening.lean Requirements.lean Handlers.lean Order.lean; do
  check_module "$module"
done
for module in ./*.lean; do
  name=${module#./}
  if [ ! -f "$build_dir/${name%.lean}.olean" ]; then
    check_module "$name"
  fi
done
