#!/bin/sh
# Compiles the model, the claims and their checks. Uses no network. Without an
# argument it also fails if a file here was not compiled, and if a theorem
# rests on an axiom of its own. ../check.sh shows that this axioms check can fail.
set -eu
CDPATH= cd -- "$(dirname -- "$0")"
build_dir=$(mktemp -d "${TMPDIR:-/tmp}/cringle-tracked.XXXXXXXXXX")
trap 'rm -rf -- "$build_dir"' 0
export LEAN_PATH="$build_dir"
for module in ${*:-Program Machine Step Reading Announce Meaning ClaimOfMeaning ClaimOfWorld Ending Claims ClaimsOfExits Small Search Random Values SearchMain Meets MeetsMore Rejects RejectsMore MeetsErrors RejectsErrors OwnsAtOnce ReaderFrames ReaderStates ReaderRules ReaderMatches ReaderSeen Ledger Balance OpenCode BlockNumbers ClosesQuietly CaughtErrors ChecksAhead LooksInTime ErrorAccounts ErrorsTold ErrorsKept StopsInside StopsReported NoErrorIsLost NumbersUsed MakesSense RuleEvents WaitingCode ValueReturned ExitIsRight Returns Unwinds FiniteEnds Owing EndsInOrder CleanupLines CleanupStages InsideOut AfterCancel Regions CanceledEnds TellsWorld CzeroShape CzeroPlan CzeroTrace CzeroFuel CzeroView CzeroSeek CzeroGrows CzeroMoves CzeroBind CzeroPart CzeroEvents CzeroSteps CzeroLines CzeroHandle CzeroStop CzeroHost CzeroScope CzeroAsk CzeroLeaves CzeroTryCatch CzeroTryFinally CzeroCall CzeroUnder CzeroRecover CzeroTidy CzeroScoped CzeroOrder CzeroWhole CzeroProved Axioms}; do
  printf 'Checking %s\n' "$module"
  lean -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean"
done
[ "$#" -eq 0 ] || exit 0
modules=
for file in ./*.lean; do
  name=$(basename "$file" .lean)
  if [ ! -f "$build_dir/$name.olean" ]; then
    printf 'FAIL: %s was not compiled\n' "$name" >&2
    exit 1
  fi
  modules="$modules $name"
done
{
  printf 'import Lean\n'
  printf 'import %s\n' $modules
  cat ../gate/Axioms.lean
} >"$build_dir/AxiomsCheck.lean"
CRINGLE_MODULES="${modules# }" lean "$build_dir/AxiomsCheck.lean"
