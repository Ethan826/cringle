import Values
/-! `sh run.sh SIZE GRAMMAR` compiles this. `sh run.sh COUNT random DEPTH SEED` runs
random programs. `sh run.sh COUNT values DEPTH SEED LOOPS` runs programs that use values. -/
open Cringle.Tracked

def main (args : List String) : IO Unit :=
  let number (n default_ : Nat) := (args[n]?.bind String.toNat?).getD default_
  if args[1]? = some "random" then Random.search (number 0 1000) (number 2 5) (number 3 1)
  else if args[1]? = some "values" then
    Values.search (number 0 1000) (number 2 5) (number 3 1) (number 4 0)
  else search (grammarNamed args[1]?) (number 0 3)
