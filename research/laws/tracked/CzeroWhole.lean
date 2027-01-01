import CzeroSteps
import CzeroOrder
/-! The start and the end of the whole run fit, around a program that fits. -/
namespace Cringle.Tracked.Meaning

/-- The exit that the reader expects. -/
def wholeExit (canceled : Option Err) : Out → Primary
  | .value v => .done v
  | .thrown no e =>
    if canceled.any (isAbort e) then .cancelled (canceled.getD e) else .defect no e
  | .leave (.stop s _) => .stopped s
  | .leave (.cancelled reason) => .cancelled reason
  | .leave (.defect no e) => .defect no e

/-- What `readsRun` does after the program. -/
def wholeEnd (out : Out) : Read Unit :=
  hear >>= fun _ => get >>= fun page : Page =>
    atOnce (.settled (wholeExit page.canceled out)
      (page.noticed.filterMap fun no => page.errors.find? (·.1 = no))) >>= fun _ =>
    get >>= fun page : Page => if page.left.isEmpty then pure () else throw .wrong

/-- The same in the words of `readsRun`. -/
def wholeRest (out : Out) : Read Unit := do
  hear
  let page ← get
  let primary : Primary := match out with
    | .value v => .done v
    | .thrown no e =>
      if page.canceled.any (isAbort e) then .cancelled (page.canceled.getD e) else .defect no e
    | .leave (.stop s _) => .stopped s
    | .leave (.cancelled reason) => .cancelled reason
    | .leave (.defect no e) => .defect no e
  let errors := page.noticed.filterMap fun no => page.errors.find? (·.1 = no)
  atOnce (.settled primary errors)
  unless (← get).left.isEmpty do throw .wrong

theorem whole_rest : wholeRest = wholeEnd := by
  funext out
  rcases out with v | ⟨no, e⟩ | x
  · rfl
  · rfl
  · cases x <;> rfl

theorem whole_accepted {fuel : Nat} {p : Prog} {t : Trace}
    (h : Stops (readsRun fuel p { left := t })) : isRunOf fuel p t = true := by
  have all : ∀ r : Except Halt (Unit × Page), Stops r →
      (match r with | .ok _ | .error .cut => true | .error _ => false) = true := by
    intro r h
    cases r with
    | ok _ => rfl
    | error e => cases e <;> first | rfl | exact h.elim
  exact all _ h

theorem whole_canceled (fuel : Nat) (p : Prog) (reason : Err) (more : Trace) :
    readsRun fuel p { left := .cancel reason :: .seen :: more } =
      wholeEnd (.leave (.cancelled reason)) { left := more, canceled := some reason } := by
  unfold readsRun
  rw [bind_ok (hear_eq _)]
  rfl

theorem whole_started (fuel : Nat) (p : Prog) (more : Trace) :
    readsRun fuel p { left := .start :: more } =
      (part (reads fuel [] p) >>= wholeEnd) { left := more } := by
  rw [← whole_rest]
  unfold readsRun
  rw [bind_ok (hear_eq _)]
  rfl

theorem whole_heeds (out : Out) : Heeds (wholeEnd out) := by
  intro page empty
  have cut (e : Event) : ∀ q : Page, q.left = [] → atOnce e q = .error .cut := by
    intro q none_
    obtain ⟨left, _, _, _, _, _, _⟩ := q
    cases none_
    rfl
  unfold wholeEnd
  rw [bind_ok (hear_eq page), bind_ok (show (get : Read Page) _ = .ok (_, _) from rfl),
    bind_error (cut _ _ empty)]
  trivial

theorem whole_exit (t : State) (o : Out) : t.settle o =
    { t with mode := .settled }.emit [.settled (wholeExit t.aborted o) t.errors] := by
  unfold State.settle wholeExit
  cases o with
  | value v => rfl
  | thrown no e => cases h : t.aborted <;> simp [isAbortOf, isAbort]
  | leave x => cases x <;> rfl

theorem whole_over {s : State} (mode : s.mode = .settled) (is : List Input) :
    ahead s is = [] := by
  have stays : ∀ is : List Input, after s is = s := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      have one : step i s = s := by
        unfold step
        rw [mode]
      show after (step i s) is = s
      rw [one]
      exact ih
  unfold ahead
  rw [stays]
  exact List.drop_length

/-- The machine has the outcome of the program, and only the exit is left. -/
theorem whole_ended {page : Page} {s : State} {is : List Input} {o : Out}
    (same : hears page = hears (pageOf s is page)) (mode : s.mode = .out o)
    (stack : s.stack = []) (errors : page.errors.Perm s.errors)
    (reached : ∃ p world, s = run p world) : Stops (wholeEnd o page) := by
  cases is with
  | nil =>
    have none_ : (pageOf s [] page).left = [] := ahead_nil s
    exact whole_heeds o page (by rw [same, hears_nil none_]; exact none_)
  | cons i rest =>
    obtain ⟨_, stack', _, _, errors'⟩ := hear_keeps s i.cancel
    have moved : step i s = (s.hear i.cancel).settle o := by
      unfold step
      rw [mode]
      dsimp only
      rw [stack'.trans stack]
    have told : (step i s).trace = (s.hear i.cancel).trace ++
        .settled (wholeExit (s.hear i.cancel).aborted o) (s.hear i.cancel).errors :: [] := by
      rw [moved, whole_exit]
      rfl
    have over : ahead (step i s) rest = [] :=
      whole_over (by rw [moved, whole_exit]; rfl) rest
    have heard := hears_event same told fun _ h => by cases h
    rw [over] at heard
    have list := order_settled reached mode errors
    unfold wholeEnd
    rw [bind_ok (hear_eq page), heard, bind_ok (show (get : Read Page) _ = .ok (_, _) from rfl)]
    dsimp only
    rw [list, bind_ok (atOnce_eq (es := []) (by rw [errors']; rfl)),
      bind_ok (show (get : Read Page) _ = .ok (_, _) from rfl)]
    show (hears _).left = []
    rw [hears_nil rfl]

theorem wholeRunFits : WholeRunFits := by
  intro pieces p world
  cases world with
  | nil => exact ⟨0, rfl⟩
  | cons i rest =>
    have trace : (run p (i :: rest)).trace =
        (step i (start p)).trace ++ ahead (step i (start p)) rest := after_trace rest _
    rw [trace]
    cases heard : i.cancel with
    | some reason =>
      have moved : step i (start p) =
          State.mk (.out (.leave (.cancelled reason))) [] 0 (some reason) [] []
            [.cancel reason, .seen] := by
        unfold step start
        dsimp only
        rw [heard]
        rfl
      have reached : ∃ q w, step i (start p) = run q w := ⟨p, [i], rfl⟩
      rw [moved] at reached ⊢
      refine ⟨0, whole_accepted ?_⟩
      refine Eq.mpr (congrArg Stops (whole_canceled 0 p reason _)) ?_
      exact whole_ended rfl rfl rfl (.refl _) reached
    | none =>
      have moved : step i (start p) = { mode := .run p, trace := [.start] } := by
        unfold step start
        dsimp only
        rw [heard]
        rfl
      have reached : ∃ q w, step i (start p) = run q w := ⟨p, [i], rfl⟩
      rw [moved] at reached ⊢
      obtain ⟨fuel, reach⟩ := pieces rest.length p []
        { left := ahead { mode := .run p, trace := [.start] } rest } _ rest [] (Nat.le_refl _) rfl
        ⟨rfl, .refl _, rfl, fun _ h => (by cases h), rfl, reached⟩
      refine ⟨fuel, whole_accepted ?_⟩
      refine Eq.mpr (congrArg Stops (whole_started fuel p _)) ?_
      rcases partFits (reads fuel [] p) []
        { left := ahead { mode := .run p, trace := [.start] } rest } _ rest []
        (fun _ => rfl) rfl reach with
        stops | ⟨out, page', s', is', read, kept, lands⟩
      · exact stops_bind stops whole_heeds
      · refine Eq.mpr (congrArg Stops (bind_ok (f := wholeEnd) read)) ?_
        have none_ : page'.replaced = none := kept
        have back : ({ page' with replaced := none } : Page) = page' := by rw [← none_]
        have fits := lands.fits
        rw [back] at fits
        exact whole_ended fits.same lands.mode fits.stack fits.errors fits.reached

end Cringle.Tracked.Meaning

