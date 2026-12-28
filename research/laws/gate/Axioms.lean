/- check.sh puts an import of every module in front of this text.
   For each theorem those modules declare, it lists the axioms the proof
   uses and fails on any beyond Lean's three standard ones. A proof with
   sorry uses sorryAx, and native_decide adds an axiom of its own. -/
open Lean

def standardAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

run_cmd do
  let env ← getEnv
  let ours := (← IO.getEnv "CRINGLE_MODULES").getD "" |>.splitOn " " |>.map String.toName
  let mut checked := 0
  for (name, info) in env.constants.map₁.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless ours.contains env.header.moduleNames[index.toNat]! do continue
    unless info matches .thmInfo _ do continue
    if name.isInternalDetail then continue
    checked := checked + 1
    for used in ← collectAxioms name do
      unless standardAxioms.contains used do
        throwError "{name} uses the axiom {used}"
  if checked == 0 then throwError "no theorems found"
  logInfo m!"{checked} theorems, counting those Lean generates, use only the standard axioms"
