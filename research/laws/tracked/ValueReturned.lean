import WaitingCode
/-! A program that returned is `Done` with its value, for the third part of C5.

`announced p` runs `p` and then a line whose label holds the value that `p` returned. All other
labels of an announced program are even, below 9, or 3 more than a multiple of 4, so no other line
can be taken for this one. The line and the `return` after it wait in the last frame of the stack.
`ReturnsValue` follows them: the program has not returned yet or never will, the line is about to
run, or it has run and only the value is left. In the last case the caller can still cancel, but the
machine does not look before it settles.

If JavaScript replaced a close of the whole program, the line runs in closed code. The mark
below the last frame shows that, and C5 then asks for nothing. The random runs reach this case. -/
namespace Cringle.Tracked

/-- What `endsWithValue` asks at one event. -/
def isEnded (before : Now) (e : Event) (_ : Now) (future : Trace) : Bool :=
  match e with
  | .code label =>
    label < 9 || label % 4 ≠ 1 || (closedBy before.layers).isSome || nextIs (fun
      | .settled (.done v) _ => label = (Line.returns v).label
      | _ => false) future
  | _ => true

/-- A label that announces no value of the whole program. -/
def IsOther (label : Nat) : Prop := label < 9 ∨ label % 4 ≠ 1

/-- The end of an announced program: the line, and the value. -/
def goesOn (v : Val) : Prog := .bind (.code (Line.returns v).label) fun _ => .ret v

theorem around_hasOnly {p : Prog} (h : p.hasOnly IsOther) {line : Line}
    (other : IsOther line.label) : (line.around p).hasOnly IsOther :=
  ⟨other, fun _ => ⟨h, fun _ => ⟨.inl (by simp [Line.label]), fun _ => trivial⟩⟩⟩

/-- Before its end, an announced program has no line that looks like the last one. -/
theorem announce_hasOnly (p : Prog) : (announce p).hasOnly IsOther := by
  induction p with
  | ret | raise | host | ask => trivial
  | code label => exact .inr (by omega)
  | stop => exact ⟨.inl (by simp [Line.label]), fun _ => trivial⟩
  | acquire release ih =>
    exact fun v => around_hasOnly (ih v) (.inr (by simp only [Line.label]; omega))
  | finalizer c ih => exact around_hasOnly ih (.inl (by simp [Line.label]))
  | bind p k ih ih' => exact ⟨ih, ih'⟩
  | call p ih | «scoped» p ih | forever p ih => exact ih
  | handle key clause p ih ih' => exact ⟨ih, ih'⟩
  | recover selects p k ih ih' => exact ⟨ih, ih'⟩
  | tryCatch p k ih ih' => exact ⟨ih, ih'⟩
  | tryFinally p c tail ih ih' => exact ⟨ih, around_hasOnly ih' (.inl (by simp [Line.label]))⟩
  | ensuring p c ih ih' => exact ⟨ih, around_hasOnly ih' (.inl (by simp [Line.label]))⟩

/-- The check asks something of a line of code only. -/
theorem isEnded_of_other {e : Event} (other : ∀ label, e = .code label → IsOther label)
    (before after : Now) (future : Trace) : isEnded before e after future = true := by
  cases e with
  | code label =>
    rcases other label rfl with small | odd
    · simp [isEnded, small]
    · simp [isEnded, odd]
  | _ => rfl

theorem Concludes.adds {s s' : State} (h : Concludes isEnded s.trace) (adds : State.Adds s s') :
    Concludes isEnded s'.trace := by
  obtain ⟨⟨more, trace, inner⟩, _⟩ := adds
  rw [trace]
  refine h.append fun e m => isEnded_of_other ?_
  rintro _ rfl
  simpa [isInner] using List.all_eq_true.mp inner _ m

/-- The invariant of an announced run. -/
inductive ReturnsValue (s : State) : Prop
  /-- The run has not started, or only its first piece is left to take apart. -/
  | starts (p : Prog) : Concludes isEnded s.trace → s.stack = [] →
      s.mode = .ready (announced p) ∨ s.mode = .run (announced p) → ReturnsValue s
  /-- The program runs, or it closed. If the line can still run, it waits in the last frame. -/
  | inside : Concludes isEnded s.trace → Carries IsOther goesOn s → ReturnsValue s
  /-- The program has returned this value, and the line comes next. -/
  | returned (v : Val) : Concludes isEnded s.trace → s.mode = .run (goesOn v) →
      IsFloor s.stack → ReturnsValue s
  | line (v : Val) (floor : Stack) : Concludes isEnded s.trace →
      s.mode = .run (.code (Line.returns v).label) → s.stack = .next (fun _ => .ret v) :: floor →
      IsFloor floor → ReturnsValue s
  /-- The line has run in code that is open, and the value goes to the end of the stack. -/
  | due (v : Val) : Waiting isEnded (Line.returns v).label s.trace →
      (∃ w, s.mode = .out (.value w) ∧ s.stack = [.next fun _ => .ret v]) ∨
        (s.mode = .run (.ret v) ∧ s.stack = []) ∨ (s.mode = .out (.value v) ∧ s.stack = []) →
      ReturnsValue s

theorem isEnded_cancels {label : Nat} {more : Trace}
    (next : nextIs (fun
      | .settled (.done v) _ => label = (Line.returns v).label
      | _ => false) more = true) (before after : Now) (cancels : Trace)
    (all : ∀ e ∈ cancels, ∃ reason, e = .cancel reason) :
    isEnded before (.code label) after (cancels ++ more) = true :=
  Bool.or_eq_true_iff.mpr (.inr ((nextIs_cancels all more).trans next))

theorem ReturnsValue.now {s : State} (h : ReturnsValue s) : endsWithValue s.trace = true := by
  show follow isEnded s.trace = true
  cases h with
  | starts _ h | inside h | returned _ h | line _ _ h => exact h.now
  | due v h =>
    simpa using h.follow [] (fun _ _ _ _ => rfl) (isEnded_cancels rfl) rfl

theorem returns_hear {s : State} (h : ReturnsValue s) (cancel : Option Err) :
    ReturnsValue (s.hear cancel) := by
  unfold State.hear
  split
  · rename_i reason _
    have more (h : Concludes isEnded s.trace) :
        Concludes isEnded (s.trace ++ [.cancel reason]) := h.snoc fun _ => rfl
    cases h with
    | starts p h stack mode => exact .starts p (more h) stack mode
    | inside h carries => exact .inside (more h) carries
    | returned v h mode floor => exact .returned v (more h) mode floor
    | line v floor h mode stack is => exact .line v floor (more h) mode stack is
    | due v h where_ => exact .due v (h.cancel reason) where_
  · exact h

/-- The line runs. In open code, the value is due from now on. In closed code nothing is. -/
theorem returns_line {s : State} {v : Val} {floor : Stack} (h : Concludes isEnded s.trace)
    (mid : Mid s .runs []) (stack : s.stack = .next (fun _ => .ret v) :: floor)
    (is : IsFloor floor) (breaks : Option Err) :
    ReturnsValue (s.begin breaks (.code (Line.returns v).label)) := by
  cases is with
  | open_ => exact .due v (h.waiting _) (.inl ⟨0, rfl, stack⟩)
  | closed x =>
    have closed : closedBy (read s.trace).layers = some x := by
      rw [← closedBy_plainly, mid.at_.2, stack]; rfl
    refine .inside (h.snoc fun future => ?_) ⟨?_, trivial⟩
    · simp [isEnded, Now.before, closed]
    · show WaitsOnly _ _ s.stack
      rw [stack]
      exact .cons (f := .next fun _ => .ret v) (fun _ => trivial) (IsFloor.closed x).ends

theorem returns_begin {s : State} (h : Concludes isEnded s.trace)
    (ends : WaitsOnly IsOther goesOn s.stack) {p : Prog} (code : p.hasOnly IsOther)
    (breaks : Option Err) : ReturnsValue (s.begin breaks p) := by
  refine .inside ?_ (State.carries_begin ends breaks code)
  by_cases is : ∃ label, p = .code label
  · obtain ⟨label, rfl⟩ := is
    exact h.snoc (isEnded_of_other (by rintro _ ⟨⟩; exact code) _ _)
  · exact h.adds (State.adds_begin s breaks fun label same => is ⟨label, same⟩)

theorem returns_answer {s : State} (h : Concludes isEnded s.trace)
    (carries : Carries IsOther goesOn s) {step : Id} {opens : Option (Id × (Val → Prog))}
    (mode : s.mode = .wait step opens) (reply : Reply) :
    ReturnsValue (s.answer step opens reply) := by
  refine .inside ?_ (State.carries_answer carries.1 mode carries.2 reply)
  have ended : Concludes isEnded (s.emit [.ended step reply]).trace := h.snoc fun _ => rfl
  cases reply with
  | pending => exact h
  | ok v => exact ended.adds (State.adds_answer_ok s step opens v)
  | fail e =>
    have thrown : Concludes isEnded ((s.emit [.ended step (.fail e)]).throw e .host).trace :=
      ended.snoc fun _ => rfl
    unfold State.answer
    dsimp only
    split
    · split
      · exact ended.adds (State.adds_look _ _)
      · exact thrown.adds (State.adds_look _ _)
    · exact thrown

/-- An outcome goes through the next frame. Only a value makes the last frame go on. -/
theorem returns_pass {s : State} {f : Frame} {k : Stack} (h : Concludes isEnded s.trace)
    (ends : WaitsOnly IsOther goesOn (f :: k)) (o : Out) :
    ReturnsValue ({ s with stack := k }.pass o f) := by
  cases ends with
  | last floor =>
    cases o with
    | value v => exact .returned v h rfl floor
    | _ => exact .inside h ⟨floor.ends, trivial⟩
  | cons top below =>
    exact .inside (Concludes.adds (s := { s with stack := k }) h (State.adds_pass _ _ _))
      (State.carries_pass (s := { s with stack := k }) below o top)

/-- The value is all that is left, so the run ends with it. A cancellation changes nothing. -/
theorem returns_settle {s : State} {v : Val}
    (h : Waiting isEnded (Line.returns v).label s.trace) (stack : s.stack = []) :
    ReturnsValue (s.settle (.value v)) := by
  refine .inside (fun more rest => ?_) ⟨?_, trivial⟩
  · have grows : (s.settle (.value v)).trace = s.trace ++ [.settled (.done v) s.errors] := rfl
    rw [grows, read_snoc] at rest
    rw [grows, List.append_assoc]
    refine h.follow _ (fun _ _ _ _ => rfl) (isEnded_cancels ?_) ?_
    · simp [nextIs]
    · exact Bool.and_eq_true_iff.mpr ⟨rfl, rest⟩
  · show WaitsOnly _ _ s.stack
    rw [stack]; exact .nil

theorem returns_step {s : State} (h : ReturnsValue s) (inStep : InStep s) (i : Input) :
    ReturnsValue (step i s) := by
  have heard := returns_hear h i.cancel
  have mode_ := (State.hear_same s i.cancel).1
  have same (m : Mode) (mode : s.mode = m) : (s.hear i.cancel).mode = m := mode_.trans mode
  unfold step
  split
  · exact h
  · rename_i p mode
    have mode' := same _ mode
    split
    · have looked (h : Concludes isEnded (s.hear i.cancel).trace)
          (ends : WaitsOnly IsOther goesOn (s.hear i.cancel).stack) :
          ReturnsValue ((s.hear i.cancel).look (.value 0)) :=
        .inside (h.adds (State.adds_look _ _)) ((State.out_look _ _).carries ends)
      cases heard with
      | starts _ h stack => exact looked h (by rw [stack]; exact .nil)
      | inside h carries => exact looked h carries.1
      | returned _ _ mode | line _ _ _ mode => simp [mode'] at mode
      | due _ _ where_ => simp [mode'] at where_
    · cases h with
      | starts q h stack is =>
        rcases is with is | is
        · obtain rfl : p = announced q := by simpa [mode] using is
          exact .starts q (h.snoc fun _ => rfl) stack (.inr rfl)
        · simp [mode] at is
      | inside h carries =>
        have code := carries.2
        rw [mode] at code
        exact .inside (h.snoc fun _ => rfl) ⟨carries.1, code⟩
      | returned _ _ is | line _ _ _ is => simp [mode] at is
      | due _ _ where_ => simp [mode] at where_
  · rename_i p mode
    have mode' := same _ mode
    have mid : Mid (s.hear i.cancel) .runs [] := by
      unfold InStep at inStep; rw [mode] at inStep; exact State.mid_hear inStep.1 _
    cases heard with
    | starts q h stack is =>
      obtain rfl : p = announced q := by simpa [mode'] using is
      refine .inside h ⟨?_, announce_hasOnly q⟩
      show WaitsOnly _ _ (.next goesOn :: (s.hear i.cancel).stack)
      rw [stack]
      exact .last .open_
    | inside h carries =>
      have code := carries.2
      rw [mode'] at code
      exact returns_begin h carries.1 code _
    | returned v h is floor =>
      obtain rfl : p = goesOn v := by simpa [mode'] using is
      exact .line v _ h rfl rfl floor
    | line v floor h is stack isFloor =>
      obtain rfl : p = .code (Line.returns v).label := by simpa [mode'] using is
      exact returns_line h mid stack isFloor _
    | due v h where_ =>
      obtain ⟨rfl, stack⟩ : p = .ret v ∧ (s.hear i.cancel).stack = [] := by
        simpa [mode'] using where_
      exact .due v h (.inr (.inr ⟨rfl, stack⟩))
  · rename_i id opens mode
    have mode' := same _ mode
    cases heard with
    | inside h carries => exact returns_answer h carries mode' _
    | starts _ _ _ is | returned _ _ is | line _ _ _ is => simp [mode'] at is
    | due _ _ where_ => simp [mode'] at where_
  · rename_i o mode
    have mode' := same _ mode
    dsimp only
    cases heard with
    | starts _ _ _ is | returned _ _ is | line _ _ _ is => simp [mode'] at is
    | inside h carries =>
      split
      · exact .inside (h.snoc fun _ => rfl) ⟨by rename_i stack; exact carries.1, trivial⟩
      · rename_i f k stack
        exact returns_pass h (stack ▸ carries.1) o
    | due v h where_ =>
      rcases where_ with ⟨w, is, stack⟩ | ⟨is, _⟩ | ⟨is, stack⟩
      · obtain rfl : o = .value w := by simpa [mode'] using is
        rw [stack]
        exact .due v h (.inr (.inl ⟨rfl, rfl⟩))
      · simp [mode'] at is
      · obtain rfl : o = .value v := by simpa [mode'] using is
        rw [stack]
        exact returns_settle h stack

/-- The last part of C5. A program that returned in open code is `Done` with its value. -/
theorem endsWithValue_always : AlwaysAnnounced endsWithValue := by
  intro p world
  suffices ∀ (world : List Input) (s : State), ReturnsValue s → InStep s →
      ReturnsValue (world.foldl (fun s i => step i s) s) from
    (this world (start (announced p)) (.starts p (fun _ h => h) rfl (.inl rfl))
      (inStep_run _ [])).now
  intro world
  induction world with
  | nil => exact fun _ h _ => h
  | cons i world ih =>
    exact fun s h inStep => ih _ (returns_step h inStep i) (inStep_step inStep i)

end Cringle.Tracked
