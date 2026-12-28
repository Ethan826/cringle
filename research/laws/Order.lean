import Widening
import Handlers

namespace Cringle.Order
open Program

inductive Request where
  | price (item : String)
  | http (item : String)

inductive Error where
  | badCount
  | unavailable

def Answer : Request → Type
  | .price _ => Nat
  | .http _ => Except Error Nat

abbrev P := Program Answer Error

def total (item : Option String) (count : Except Error Nat) : P Nat :=
  Program.bind (ofOption item) fun name =>
    Program.bind (ofResult count) fun n =>
      .ask (.price name) (fun each => .done (Nat.mul each n))

def fixed (cost : Nat) : (q : Request) → P (Answer q)
  | .price _ => .done cost
  | .http item => forward (Answer := Answer) (Request.http item)

def online : (q : Request) → P (Answer q)
  | .price item => .ask (.http item) (fun response => ofResult response)
  | .http item => forward (Answer := Answer) (Request.http item)

theorem missing_first (count : Except Error Nat) :
    total none count = .absent := rfl

theorem failed_count (item : String) (e : Error) :
    total (some item) (.error e) = .failed e := rfl

theorem constant_total (item : String) (n cost : Nat) :
    handle (fixed cost) (total (some item) (.ok n)) = .done (cost * n) := rfl

theorem online_total (item : String) (n : Nat) :
    handle online (total (some item) (.ok n)) =
      .ask (.http item) (fun response => map (fun each => each * n) (ofResult response)) := rfl

/-- In this example HTTP can supply any Error, so the row must retain
every such failure as well as the network request itself. -/
theorem online_signals (item : String) (n : Nat) (s : Signal Request Error) :
    may (handle online (total (some item) (.ok n))) s ↔
      s = .request (.http item) ∨ ∃ e, s = .failure e := by
  rw [online_total, may]
  constructor
  · rintro (http | ⟨response, h⟩)
    · exact .inl http
    · change Except Error Nat at response
      cases response with
      | error e => exact .inr ⟨e, h⟩
      | ok _ => exact False.elim h
  · rintro (http | ⟨e, rfl⟩)
    · exact .inl http
    · exact .inr ⟨Except.error e, rfl⟩

-- A boundary policy classifies every lookup failure as unavailable.
def classified : (q : Request) → P (Answer q)
  | .price item => .ask (.http item) fun response =>
      match (response : Except Error Nat) with
      | .error _ => .failed .unavailable
      | .ok cost => .done cost
  | .http item => forward (Answer := Answer) (Request.http item)

theorem classified_signals (item : String) (n : Nat) (s : Signal Request Error) :
    may (handle classified (total (some item) (.ok n))) s ↔
      s = .request (.http item) ∨ s = .failure .unavailable := by
  constructor
  · rintro (http | ⟨response, h⟩)
    · exact .inl http
    · change Except Error Nat at response
      cases response with
      | error _ => exact .inr h
      | ok _ => exact False.elim h
  · rintro (http | rfl)
    · exact .inl http
    · exact .inr ⟨Except.error Error.unavailable, rfl⟩

end Cringle.Order
