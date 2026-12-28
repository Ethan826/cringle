import Lean.Data.Json
import Order

/- Execute Order.lean itself. Only the HTTP reply comes from the test.
   See README.md for the comparison domain. -/
namespace Cringle.Order
open Lean (Json toJson)

private def errorName : Error → String
  | .badCount => "BadCount"
  | .unavailable => "Unavailable"

private def encode : Except Error Nat → Json
  | .ok n => toJson n
  | .error e => toJson (errorName e)

private def terminal : P Nat → IO Json
  | .done n => pure <| Json.arr #[toJson "Done", toJson n]
  | .absent => pure <| toJson ["None"]
  | .failed e => pure <| toJson ["Failure", errorName e]
  | .ask _ _ => throw <| IO.userError "Unexpected additional request"

private def observe (reply : Except Error Nat) (p : P Nat) : IO Json := do
  match p with
  | .ask (.http item) next =>
    return Json.arr #[toJson [item], ← terminal (next reply)]
  | .ask (.price _) _ => throw <| IO.userError "Price still open"
  | _ => return Json.arr #[Json.arr #[], ← terminal p]

private def prices : List Nat := [0, 1, 4, 94906265]

def orderCases : IO Json := do
  let mut rows := #[]
  let counts : List (Except Error Nat) := [.error .badCount, .ok 0, .ok 1, .ok 3, .ok 94906265]
  let replies := prices.map Except.ok ++ [.error Error.badCount, .error Error.unavailable]
  for item in [none, some "", some "tea", some "café"] do
    for count in counts do
      let source := total item count
      let row := fun mode reply trace =>
        let inputs := Json.arr #[toJson item, encode count, toJson (mode : String), encode reply]
        Json.arr #[inputs, trace]
      for cost in prices do
        let trace ← observe (.ok cost) (Program.handle (fixed cost) source)
        rows := rows.push (row "fixed" (.ok cost) trace)
      for reply in replies do
        let raw ← observe reply (Program.handle online source)
        let mapped ← observe reply (Program.handle classified source)
        rows := rows.push (row "online" reply raw)
        rows := rows.push (row "classified" reply mapped)
  return Json.arr rows

end Cringle.Order

def main : IO Unit := do
  IO.println (← Cringle.Order.orderCases).compress
