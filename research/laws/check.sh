#!/bin/sh
# Compiles every module in this folder with warnings as errors, then checks
# the axioms of every theorem. Before that it plants a theorem that rests on
# an axiom of its own and requires the axioms check to reject it by name.
set -eu

CDPATH= cd -- "$(dirname -- "$0")"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/cringle-lean.XXXXXXXXXX")
trap 'rm -rf -- "$build_dir"' 0
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build_dir"

check_module() {
  printf 'Checking %s\n' "$1"
  lean -DwarningAsError=true -o "$build_dir/$(basename "$1" .lean).olean" "$1"
}

# Usage: check_axioms MODULE...
check_axioms() {
  {
    printf 'import Lean\n'
    printf 'import %s\n' "$@"
    cat gate/Axioms.lean
  } >"$build_dir/AxiomsCheck.lean"
  CRINGLE_MODULES="$*" lean "$build_dir/AxiomsCheck.lean"
}

# Modules that others import come first.
for module in Program.lean Map.lean Do.lean SingleShot.lean Widening.lean Requirements.lean Handlers.lean Order.lean; do
  check_module "$module"
done
for module in ./*.lean; do
  name=${module#./}
  if [ ! -f "$build_dir/${name%.lean}.olean" ]; then
    check_module "$name"
  fi
done

check_module gate/planted/Planted.lean
if planted=$(check_axioms Planted 2>&1); then
  echo 'FAIL: the axioms check accepted the planted axiom' >&2
  exit 1
fi
case $planted in
  *'Cringle.Planted.wrong uses the axiom Cringle.Planted.assumed'*) ;;
  *)
    printf 'FAIL: the axioms check failed for another reason:\n%s\n' "$planted" >&2
    exit 1
    ;;
esac

# Module names here hold no spaces, so the list may split into words.
# shellcheck disable=SC2046
check_axioms $(for module in ./*.lean; do basename "$module" .lean; done)

# Reuse the freshly checked modules. Keep the proof-only command independent
# of the JavaScript runtimes.
if [ "${1:-}" = "--compare" ]; then
  lean -DwarningAsError=true --run OrderCases.lean > "$build_dir/orders.json"
  for runtime in bun node; do
    printf 'Checking price handlers on %s\n' "$runtime"
    "$runtime" ../../sketch/do/compare-order.mjs "$build_dir/orders.json"
  done
fi
