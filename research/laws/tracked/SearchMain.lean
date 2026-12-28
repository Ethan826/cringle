import Random
/-! `sh run.sh SIZE GRAMMAR` compiles this. `sh run.sh COUNT random DEPTH SEED` runs
random programs. -/
open Cringle.Tracked

def main (args : List String) : IO Unit :=
  let number (n default_ : Nat) := (args[n]?.bind String.toNat?).getD default_
  if args[1]? = some "random" then Random.search (number 0 1000) (number 2 5) (number 3 1)
  else search (grammarNamed args[1]?) (number 0 3)
