import ClaimOfMeaning
/-! How a page of the reader of C0 and a state of the machine fit together. Definitions only.

While a piece of a program runs, the stack below it changes in two ways only. A scope gets more to
release, which `fill` puts back, and `remember` writes down that JavaScript replaced an exit. -/
namespace Cringle.Tracked.Meaning

/-- The state after these inputs. -/
def after (s : State) (is : List Input) : State := is.foldl (fun s i => step i s) s

/-- What these inputs add to the trace. -/
def ahead (s : State) (is : List Input) : Trace := (after s is).trace.drop s.trace.length

/-- What surrounds the code above this stack, as the reader says it. `hidden` is the handler whose
clause runs, as in `seek`. Cleanup and closing exits count also in the hidden part. -/
def view : Option Id → Stack → List Around
  | _, [] => []
  | hidden, .cleaning .. :: k => .cleanup :: view hidden k
  | hidden, .inFinally _ (.leave x) _ :: k => .closing x :: view hidden k
  | hidden, .closer x :: k => .closing x :: view hidden k
  | none, .clause h :: k => view (some h) k
  | some h, .handle id _ _ :: k => view (if id = h then none else some h) k
  | none, .handle id key clause :: k => .handler id key clause :: view none k
  | none, .recover id selects _ :: k => .recovery id selects :: view none k
  | none, .guard id .scope _ :: k => .scope id :: view none k
  | hidden, _ :: k => view hidden k

/-- Cleanup of the library, or an exit that closes the code here. -/
def Around.isBarrier : Around → Bool
  | .cleanup | .closing _ => true
  | _ => false

/-- Behind the first barrier, no question of the reader can tell where another one is. -/
def norm : List Around → List Around
  | [] => []
  | a :: rest => if a.isBarrier then a :: rest.filter (!·.isBarrier) else a :: norm rest

/-- The exits that can leave code with these surroundings. -/
def Allows : List Around → Exit → Prop
  | [], _ => True
  | .closing x :: _, y => y = x
  | .cleanup :: _, _ => False
  | .recovery id _ :: rest, y => (∃ s, y = .stop s (some id)) ∨ Allows rest y
  | _ :: rest, y => Allows rest y

/-- What `here` answers. -/
def surrounds (replaced : Option Exit) (around : List Around) : List Around :=
  match replaced with
  | some x => .closing x :: around
  | none => around

def jobsOf (scope : Id) (owed : List (Id × Id × Prog)) : List Job :=
  (owed.filter (·.1 = scope)).map fun o => ⟨some o.2.1, o.2.2⟩

/-- Gives each open scope what the page says it owes. -/
def fill (owed : List (Id × Id × Prog)) (k : Stack) : Stack :=
  k.map fun
    | .guard id .scope _ => .guard id .scope (jobsOf id owed)
    | f => f

/-- What `hear` does to a page. -/
def hears (page : Page) : Page :=
  match page.left, page.canceled with
  | .cancel reason :: rest, none => { page with left := rest, canceled := some reason }
  | _, _ => page

/-- The page that has read exactly what the machine has done. -/
def pageOf (s : State) (is : List Input) (page : Page) : Page :=
  { page with left := ahead s is, fresh := s.fresh, canceled := s.aborted, noticed := s.noticed }

/-- The page and the state are at the same place, with `is` still to come. The reader may have heard
a cancellation earlier or later than the machine, so both sides hear first. -/
structure Fits (page : Page) (s : State) (is : List Input) (k : Stack) (around : List Around) :
    Prop where
  same : hears page = hears (pageOf s is page)
  errors : page.errors.Perm s.errors
  stack : s.stack = fill page.owed k
  owed : ∀ o ∈ page.owed, o.1 < s.fresh
  around : norm (surrounds page.replaced around) = norm (view none k)
  reached : ∃ p world, s = run p world

/-- How a piece changes the stack below it, and the reader's `replaced` with it. -/
inductive Grows : Option Exit → Stack → Option Exit → Stack → Prop
  | same {r k} : Grows r k r k
  | more {r k r' k' x} : Grows r k r' k' → Allows (view none k') x →
      Grows r k (r' <|> some x) (remember x k')

/-- The machine is back on the stack below the piece, with this outcome, and the page fits. -/
structure Lands (page : Page) (s : State) (is : List Input) (k : Stack) (around : List Around)
    (out : Out) (page' : Page) (s' : State) (is' : List Input) (k' : Stack) : Prop where
  used : ∃ used, is = used ++ is' ∧ s' = after s used
  mode : s'.mode = .out out
  fits : Fits page' s' is' k' around
  grows : Grows page.replaced k page'.replaced k'
  allows : ∀ x, out = .leave x → Allows (surrounds page'.replaced around) x

/-- The trace is over. The reader says so, or has read all of it and found no fault. Only a
cancellation may be left, which the machine recorded in a step that says nothing else. -/
def Stops {α : Type} : Except Halt (α × Page) → Prop
  | .error .cut => True
  | .ok (_, page) => (hears page).left = []
  | _ => False

/-- The reader goes through a piece as the machine does. -/
def Reaches (m : Read Out) (page : Page) (s : State) (is : List Input) (k : Stack)
    (around : List Around) : Prop :=
  Stops (m page) ∨ ∃ out page' s' is' k',
    m page = .ok (out, page') ∧ Lands page s is k around out page' s' is' k'

/-- The main statement for one piece, and at most `most` inputs. -/
def PieceAt (most : Nat) (p : Prog) : Prop :=
  ∀ around page s is k, is.length ≤ most → s.mode = .run p → Fits page s is k around →
    ∃ fuel, Reaches (reads fuel around p) page s is k around

def Pieces (most : Nat) : Prop := ∀ p, PieceAt most p

end Cringle.Tracked.Meaning
