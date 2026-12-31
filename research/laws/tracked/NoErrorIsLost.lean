import ErrorsKept
import StopsInside
import StopsReported
/-! The proof of C4: no error disappears, except in a plain `finally`.

`KeepsErrors` holds until the run settles, and the first three parts of C4 hold after any number
of steps. `KeepsErrors` says that the reader's list of caught errors is the machine's, with those
that are still on their way or that a block keeps, both in the order in which the library caught
them. When the run settles, the stack is empty. At most one error is then on its way, and it ends
the run. Without that error, the two lists are the same. ErrorAccounts.lean has the lists,
ErrorsTold.lean and ErrorsKept.lean the rules, and StopsInside.lean the way of a stop. The fourth
part of C4 is about programs that announce their stops, and StopsReported.lean proves it. -/
namespace Cringle.Tracked

/-! ## An outcome goes through one frame -/

theorem keeps_endFinally {s : State} {id : Id} {out result : Out} {tail : Tail}
    (h : Told s (result.errors ++ out.errors)) (quiet : s.isQuiet)
    (reaches : State.Reaches s (.inFinally id out tail) result) :
    KeepsErrors (s.endFinally id out tail result) := by
  obtain ⟨top, rest, layers, plainly, _⟩ := State.layers_cons reaches.at_.2
  obtain ⟨failed, rfl, _⟩ := State.plainly_cleaning plainly
  have fair (how : Ending) := fair_mild (e := .left id .plain how) reaches.at_.1 rfl
  have quiets (how : Ending) : (s.emit [.left id .plain how]).isQuiet := by
    show (read (s.trace ++ [_])).isQuiet
    rw [read_snoc]
    refine leave_quiet (reachEnd_quiet quiet) _ fun b kind out failed rest top => ?_
    rw [layers] at top
    simp_all
  have finished : result.errors = [] → Told (s.emit [.left id .plain .finished]) out.errors :=
    fun none => (h.event (e := .left id .plain .finished) (fair _)
      ((leave_errors _).trans (reachEnd_errors _))).of
      (.of_eq (by rw [none]; rfl))
  have early (how : Ending) (is : how ≠ .finished) :
      Told (s.emit [.left id .plain how]) result.errors := by
    cases out with
    | thrown no e =>
      have reads : ((read s.trace).react (.left id .plain how)).errors =
          (read s.trace).errors.filter (·.1 ≠ no) := by
        rw [← reachEnd_errors (read s.trace)]
        show ((read s.trace).reachEnd.leave how).errors = _
        unfold Now.leave
        rw [layers]
        cases how <;> first | rfl | exact absurd rfl is
      refine ⟨?_, ?_⟩
      · show follow _ (s.trace ++ [_]) = true
        rw [follow_snoc (fun before e _ => isFair before e), h.fair]
        exact fair how
      · show Accounts (read (s.trace ++ [_])).errors _ _ _
        rw [read_snoc, reads]
        refine (h.accounts.perm ?_).drop (gone := [(no, e)]) (by simp)
        exact List.perm_append_comm.append_right _
    | _ =>
      refine (h.event (e := .left id .plain how) (fair how) ?_).of
        (.of_eq (by simp [Out.errors, State.emit]))
      refine Eq.trans ?_ (reachEnd_errors _)
      show ((read s.trace).reachEnd.leave how).errors = _
      unfold Now.leave
      rw [layers]
      cases how <;> dsimp only <;> split <;> first | rfl | simp_all
  unfold State.endFinally
  dsimp only
  split
  · exact ⟨(finished rfl).of (.refl _), quiets _⟩
  · refine ⟨(early .jumped (by simp)).of (.of_eq ?_), quiets _⟩
    simp only [State.go, State.emit]
    split <;> simp [waitingIn_remember, Mode.errors, Out.errors]
  · refine ⟨(early .cut (by simp)).of (.of_eq ?_), quiets _⟩
    simp only [State.go, State.emit]
    split <;> simp [waitingIn_remember, Mode.errors]

theorem keeps_guard {s : State} {id : Id} {kind : Kind} {owed : List Job} {o : Out} {k : Stack}
    (inStep : InStep s) (h : Told { s with stack := k } o.errors) (quiet : s.isQuiet)
    (mode : s.mode = .out o) (stack : s.stack = .guard id kind owed :: k) :
    KeepsErrors ({ s with stack := k }.pass o (.guard id kind owed)) := by
  have opens := State.opens_guard inStep mode stack
  have stack_ := State.stack_catchOut { s with stack := k } o
  have reaches := State.reaches_of_good inStep mode stack rfl
  have sound := reaches.sound
  have librarys : kind.isLibrarys = true := by
    cases kind <;> simp_all [isSound, Kind.isLibrarys]
  have told : Told (State.catchOut { s with stack := k } o) o.errors ∧
      (State.catchOut { s with stack := k } o).isQuiet ∧
      isFair (read (State.catchOut { s with stack := k } o).trace).reachEnd
        (.clean id kind (State.why o)) = true := by
    cases o with
    | thrown no e =>
      have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
      have told := h.notice (.inl mid.at_.1) (fun e' m => other_number mid e'
        (by rw [stack]; exact m))
      refine ⟨told, quiet_notice (s := { s with stack := k }) quiet no, fair_of ?_⟩
      have caught := told.hasCaught (e := (no, e)) (by simp)
        (State.noticed_notice { s with stack := k } no).2
      have way := opens.way
      simp only [State.catchOut] at way
      show isPassed (read (State.notice { s with stack := k } no).trace).reachEnd _ = true
      generalize read (State.notice { s with stack := k } no).trace = now at way caught ⊢
      have caught : now.reachEnd.hasCaught no = true := by
        unfold Now.hasCaught; rw [reachEnd_errors]; exact caught
      cases reached : now.reachEnd.way <;>
        simp_all [isPassed, Way.out]
    | value v => exact ⟨h, quiet, fair_of (isPassed_easy
        (easy_of_way reaches.at_.1 (.inl rfl)) (by simp) (by simp))⟩
    | leave x => exact ⟨h, quiet, fair_of (isPassed_easy
        (easy_of_way reaches.at_.1 (.inr (.inr ⟨x, rfl⟩))) (by simp) (by simp))⟩
  obtain ⟨told, quiet', fair⟩ := told
  have told := told.event (e := .clean id kind (State.why o)) fair (reachEnd_errors _)
  have quiet' := quiet_emit (e := .clean id kind (State.why o)) quiet'
  suffices KeepsErrors (((State.catchOut { s with stack := k } o).emit
    [.clean id kind (State.why o)]).tidy id kind owed o []) by cases o <;> exact this
  cases kind with
  | «scope» =>
    refine keeps_tidy (told.of (.of_eq (by cases o <;> rfl))) quiet'
      (State.cleaned_scope opens ?_) fun _ _ _ m => absurd m List.not_mem_nil
    rw [stack_]
    have down : ∀ x, o = .leave x → goesDown x k = true := fun x same => by
      simpa [goesDown] using reaches.down x same
    cases o <;> simp_all [isSound, Kind.isLibrarys]
  | «ensuring» =>
    match owed, sound with
    | [⟨none, cleanup⟩], _ =>
      exact ⟨told.of (.of_eq (by cases o <;> rfl)) (by simp [State.tidy, State.push, State.go,
        State.emit]), by simpa [State.isQuiet, State.tidy, State.push, State.go, State.emit]
          using quiet'⟩
  | _ => simp [Kind.isLibrarys] at librarys

theorem keeps_cleaning {s : State} {id : Id} {kind : Kind} {owed : List Job} {out o : Out}
    {errors : List (Nat × Err)} {k : Stack} (inStep : InStep s) (caught : KeepsCaught s)
    (h : Told s o.errors) (quiet : s.isQuiet) (mode : s.mode = .out o)
    (stack : s.stack = .cleaning id kind owed out errors :: k) :
    KeepsErrors ({ s with stack := k }.pass o (.cleaning id kind owed out errors)) := by
  obtain ⟨s', errors', cleaned, same, _, listed, over⟩ :=
    State.cleaned_piece_exactly inStep mode stack
  have waits : waitingIn s.stack = heldBy out errors ++ waitingIn k := by
    rw [stack, waitingIn_cons]; cases out <;> rfl
  rw [same]
  suffices Told s' (heldBy out errors') ∧ s'.isQuiet from keeps_tidy this.1 this.2 cleaned
    (listed (by rintro v rfl e m; exact caught e (by
      rw [stack]; exact List.mem_append.mpr (.inl m))))
  cases o with
  | thrown no e =>
    have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
    have other := other_number mid
    have swap : ([(no, e)] ++ waitingIn s.stack).Perm
        ((heldBy out errors ++ [(no, e)]) ++ waitingIn k) := by
      rw [waits, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    cases out with
    | value v =>
      obtain ⟨rfl, rfl⟩ := over
      have moved : State.notice { s with stack := k } no = { s.notice no with stack := k } := by
        unfold State.notice; split <;> rfl
      rw [moved]
      exact ⟨(h.notice (.inl mid.at_.1) other).of (by rw [State.stack_notice]; exact swap),
        quiet_notice quiet no⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := over
      have moved : State.note { s with stack := k } [(no, e)] =
          { s.note [(no, e)] with stack := k } := by
        simp only [State.note, List.foldl, State.notice]; split <;> rfl
      rw [moved]
      exact ⟨(h.note (.inl mid.at_.1) other).of (.of_eq (by
        rw [(noted_errors s _).1, waits]; simp)), quiet_notice quiet no⟩
  | _ =>
    obtain ⟨rfl, rfl⟩ := over
    exact ⟨h.of (.of_eq (by rw [waits]; simp [Out.errors])), quiet⟩

theorem keeps_pass {s : State} {o : Out} {f : Frame} {k : Stack} (inStep : InStep s)
    (h : KeepsErrors s) (caught : KeepsCaught s) (mode : s.mode = .out o)
    (stack : s.stack = f :: k) :
    KeepsErrors ({ s with stack := k }.pass o f) := by
  obtain ⟨told, quiet⟩ := h
  have told : Told s o.errors := by
    simpa [TellsAll, mode, Mode.errors] using told
  have below (none : f.waiting = []) : Told { s with stack := k } o.errors :=
    told.of (.of_eq (by rw [stack, waitingIn_cons, none]; rfl))
  have quiet_ : ({ s with stack := k } : State).isQuiet := quiet
  have goesOn (none : f.waiting = []) :
      KeepsErrors { s with stack := k, mode := .out o } := ⟨(below none).of (.refl _), quiet⟩
  have mid (no : Nat) (e : Err) (is : o = .thrown no e) : Mid s (.throws no e) [no] := by
    subst is; simpa [InStep, mode] using inStep
  cases f with
  | next next => cases o <;> first
      | exact goesOn rfl | exact ⟨(below rfl).of (.refl _), quiet⟩
  | closedCallee x => cases o <;> first
      | exact goesOn rfl | exact ⟨(below rfl).of (.refl _), quiet⟩
  | tryCatch next =>
    cases o with
    | thrown no e =>
      have way := (mid no e rfl).at_.1
      refine ⟨⟨?_, ?_⟩, quiet_emit (e := .caught no) quiet_⟩
      · show follow _ (s.trace ++ [.caught no]) = true
        rw [follow_snoc (fun before e _ => isFair before e), told.fair]
        exact fair_mild (now := read s.trace) (o := .thrown no e) way rfl
      · show Accounts (read (s.trace ++ [.caught no])).errors _ _ _
        rw [read_snoc]
        exact (below rfl).accounts.drop (gone := [(no, e)]) (by simp)
    | _ => exact goesOn rfl
  | closer x =>
    cases o with
    | thrown no e =>
      have mid := mid no e rfl
      exact ⟨((below rfl).note (.inl mid.at_.1) fun e' m => other_number mid e'
        (by rw [stack]; exact m)).of (.refl _), quiet_notice quiet_ no⟩
    | _ => exact ⟨(below rfl).of (.refl _), quiet⟩
  | guard => exact keeps_guard inStep (below rfl) quiet mode stack
  | cleaning => exact keeps_cleaning inStep caught told quiet mode stack
  | recover id selects next =>
    have reaches := State.reaches_of_good inStep mode stack rfl
    have left := keeps_left (below rfl) quiet_ reaches rfl rfl
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show KeepsErrors (if to = some id then _ else _ : State)
        split
        · exact keeps_recovered _ (below rfl) quiet_ reaches
        · exact left
      | _ => exact left
    | _ => exact left
  | clause id =>
    have reaches := State.reaches_of_good inStep mode stack rfl
    have passes := State.passes_answered inStep mode stack
    have told := (below rfl).event (e := .answered id (State.why o))
      (fair_mild reaches.at_.1 rfl) (reachEnd_errors _)
    have quiet := quiet_emit (e := .answered id (State.why o)) quiet_
    cases o with
    | leave x => exact ⟨told.of (.refl _), quiet⟩
    | _ => exact keeps_look told passes quiet
  | tryFinally id cleanup tail =>
    have reaches := State.reaches_of_good inStep mode stack rfl
    exact ⟨((below rfl).event (e := .clean id .plain (State.why o))
      (fair_mild reaches.at_.1 rfl) (reachEnd_errors _)).of (.refl _), quiet_emit quiet_⟩
  | inFinally id out tail =>
    refine keeps_endFinally (told.of (.of_eq ?_)) quiet_
      (State.reaches_of_good inStep mode stack rfl)
    rw [stack, waitingIn_cons, List.append_assoc]; rfl
  | _ => exact keeps_left (below rfl) quiet_ (State.reaches_of_good inStep mode stack rfl) rfl rfl

/-! ## Code runs -/

theorem keeps_refuse {s : State} (h : Told s []) (quiet : s.isQuiet) (mid : Mid s .runs [])
    (x : Exit) : KeepsErrors (s.refuse x) :=
  ⟨h.report mid x .refused (fair_report (easy_of_way mid.at_.1 (.inl rfl)) _ (.inl rfl)) (by simp),
    quiet_report quiet _ _⟩

theorem keeps_throw {s : State} (h : Told s []) (quiet : s.isQuiet) (mid : Mid s .runs [])
    (e : Err) (by_ : By) (fair : isFair (read s.trace) (.raised s.fresh e by_) = true)
    (single : ∀ v parts, e = .cleanup v parts → by_ ≠ .library) : KeepsErrors (s.throw e by_) :=
  ⟨h.throw mid e by_ fair single, quiet_emit quiet⟩

theorem not_eq {b : Bool} (h : b = false) : (!b) = true := by rw [h]; rfl

theorem keeps_stop {s : State} (h : Told s []) (quiet : s.isQuiet) (mid : Mid s .runs [])
    (reason : Stop) : KeepsErrors (s.stop reason) := by
  have easy := easy_of_way mid.at_.1 (.inl rfl)
  unfold State.stop
  dsimp only
  have same (to : Option Id) : ((read s.trace).react (.stopped reason to)).errors =
      (read s.trace).errors := rfl
  split
  · exact keeps_refuse h quiet mid _
  · rename_i id _ _ found
    exact ⟨(h.event (e := .stopped reason (some id)) (fair_of
      (isPassed_easy easy (by simp) (by simp))
      ⟨rfl, not_eq ((mid.aboveRecovery _).trans (not_inside_of_found found))⟩) (same _)).of
      (.refl _), quiet_emit quiet⟩
  · rename_i found
    exact ⟨(h.event (e := .stopped reason none) (fair_of (isPassed_easy easy (by simp) (by simp))
      ⟨rfl, not_eq (mid.isInCleanup.trans (not_inside_of_nothing found))⟩) (same _)).of
      (.refl _), quiet_emit quiet⟩
  · rename_i refused found nothing
    have inside : isInCleanup (read s.trace).layers = true := by
      refine mid.isInCleanup.trans (inside_of_sought (want := fun
        | .recover _ selects _ => selects reason ≠ .passes
        | _ => false) (hidden := none) mid.sound ?_)
      generalize sought : seek _ false none s.stack = result at *
      cases result with
      | refused x => exact absurd rfl (refused x)
      | nothing inside => cases inside <;> simp_all
      | found f inside =>
        cases inside with
        | true => exact .inl ⟨f, rfl⟩
        | false =>
          have wants := wanted_of_found sought
          cases f <;> simp_all
    exact keeps_throw h quiet mid _ _ (fair_of (isPassed_easy easy (by simp) (by simp))
      ⟨rfl, inside⟩) (by simp)

theorem keeps_start {s : State} (h : Told s []) (quiet : s.isQuiet) (mid : Mid s .runs [])
    (bare : isBare s.stack = true) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    {by_ : By} (ends : by_.endsRun = true := by rfl) : KeepsErrors (s.start breaks opens by_) := by
  have easy := easy_of_way mid.at_.1 (.inl rfl)
  unfold State.start
  split
  · exact keeps_refuse h quiet mid _
  · exact keeps_look (o := .value 0) h ⟨mid, bare⟩ quiet
  · rename_i e _ _ _
    have other : by_ ≠ .library := by rcases By.either ends with rfl | rfl <;> simp
    have told := h.event (e := .raised s.fresh e by_) (fair_thrown easy _ _ other)
      ((throw_errors _ _ _ _ fun _ _ _ => other).trans (run_errors _))
    exact ⟨told.of (.refl _), quiet_emit quiet⟩
  · exact ⟨(h.easy (e := .began ..) easy rfl).of (.refl _), quiet_emit quiet⟩

theorem keeps_unanswered {s : State} (h : Told s []) (quiet : s.isQuiet) (mid : Mid s .runs [])
    (bare : isBare s.stack = true) : KeepsErrors s.unanswered := by
  unfold State.unanswered
  split
  · exact keeps_start h quiet mid bare _ none
  · exact keeps_throw h quiet mid _ _ (fair_of (isPassed_easy
      (easy_of_way mid.at_.1 (.inl rfl)) (by simp) (by simp))) (by simp)

theorem keeps_reserve {s : State} (h : Told s []) (quiet : s.isQuiet) (mid : Mid s .runs [])
    (bare : isBare s.stack = true) {next : Id → State} (goes : ∀ id, KeepsErrors (next id)) :
    KeepsErrors (s.reserve next) := by
  unfold State.reserve
  dsimp only
  split
  · exact keeps_refuse h quiet mid _
  · exact goes _
  · exact keeps_unanswered h quiet mid bare

theorem keeps_begin {s : State} (h : Told s []) (quiet : s.isQuiet) (mid : Mid s .runs [])
    (bare : isBare s.stack = true) (breaks : Option Err) (p : Prog) :
    KeepsErrors (s.begin breaks p) := by
  have easy := easy_of_way mid.at_.1 (.inl rfl)
  cases p with
  | ret | bind | tryCatch | forever => exact ⟨h.of (.refl _), quiet⟩
  | code label => exact ⟨(h.easy (e := .code label) easy rfl).of (.refl _), quiet_emit quiet⟩
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    exact ⟨(h.easy (e := .enter s.fresh _) easy rfl).of (.refl _), quiet_emit quiet⟩
  | raise e => exact keeps_throw h quiet mid _ _ (fair_thrown easy _ _ (by simp)) (by simp)
  | stop reason => exact keeps_stop h quiet mid reason
  | host => exact keeps_start h quiet mid bare _ _
  | acquire => exact keeps_reserve h quiet mid bare fun _ => keeps_start h quiet mid bare _ _
  | finalizer =>
    refine keeps_reserve h quiet mid bare fun _ =>
      ⟨(h.easy (e := .owned ..) easy rfl).of (.of_eq ?_), quiet_emit quiet⟩
    exact (waitingIn_own _ _ _).symm
  | ask key v =>
    show KeepsErrors (s.ask key v)
    unfold State.ask
    dsimp only
    split
    · exact keeps_refuse h quiet mid _
    · exact ⟨(h.easy (e := .asked _) easy rfl).of (.refl _), quiet_emit quiet⟩
    · exact keeps_unanswered h quiet mid bare

/-- The host answers. An error of the host is thrown at the step, or it is the abort. -/
theorem keeps_answer {s : State} {step : Id} {opens : Option (Id × (Val → Prog))}
    (h : Told s []) (quiet : s.isQuiet) (mid : Mid s (.waits step) [])
    (bare : isBare s.stack = true) (mode : s.mode = .wait step opens) (reply : Reply) :
    KeepsErrors (s.answer step opens reply) := by
  have easy := easy_of_way mid.at_.1 (.inr (.inl ⟨step, rfl⟩))
  have told := h.easy (e := .ended step reply) easy rfl
  have quiet' : (s.emit [.ended step reply]).isQuiet := quiet_emit quiet
  have ended (way : Way) (reads : (read s.trace).react (.ended step reply) =
      { read s.trace with way }) : Mid (s.emit [.ended step reply]) way [] := by
    have reads : read (s.emit [.ended step reply]).trace = _ := (read_emit _ _).trans reads
    exact ⟨reads ▸ ⟨rfl, mid.at_.2⟩, reads ▸ mid.canceled, mid.sound, reads ▸ mid.tracks⟩
  cases reply with
  | pending =>
    refine ⟨?_, quiet⟩
    show Told s s.mode.errors
    rw [mode]
    exact h
  | ok v =>
    have mid := ended .runs rfl
    cases opens with
    | none => exact keeps_look (o := .value v) told ⟨mid, bare⟩ quiet'
    | some pair =>
      obtain ⟨scope, release⟩ := pair
      have owned := told.easy (e := .owned step scope) (easy_of_way mid.at_.1 (.inl rfl)) rfl
      exact keeps_look (o := .value v) (owned.of (.of_eq (waitingIn_own _ _ _).symm))
        ⟨State.mid_own mid scope step (job := ⟨step, release v⟩) rfl s.mode,
          State.bare_own bare scope _⟩ (quiet_emit quiet')
  | fail e =>
    have mid := ended (.fails e .host) rfl
    have easy : (read (s.emit [.ended step (.fail e)]).trace).isEasy :=
      ⟨quiet', by rw [mid.at_.1]; rfl⟩
    have thrown := told.throw mid e .host (fair_thrown easy _ _ (by simp)) (by simp)
    have mid' := State.mid_throw mid (e := e) (by_ := .host) (by simp) (by simp)
      (by simp [isRefusal]) (.inl ⟨rfl, by simp⟩)
    unfold State.answer
    dsimp only
    split
    · rename_i aborted free
      split
      · unfold State.look
        rw [aborted, free]
        exact ⟨(told.easy (e := .seen) easy rfl).of (.refl _), quiet_emit quiet'⟩
      · exact keeps_look (o := .thrown _ e) thrown mid' (quiet_emit quiet')
    · exact ⟨thrown, quiet_emit quiet'⟩

/-! ## The run -/

theorem keeps_hear {s : State} (h : KeepsErrors s) (cancel : Option Err) :
    KeepsErrors (s.hear cancel) := by
  unfold State.hear
  split
  · rename_i reason _
    refine ⟨(h.1.event (e := .cancel reason) (fair_of ?_) rfl).of (.refl _), quiet_emit h.2⟩
    have quiet := h.2
    unfold State.isQuiet Now.isQuiet at quiet
    show isPassed (read s.trace) _ = true
    cases way : (read s.trace).way with
    | fails e by_ => cases by_ <;> simp_all [isPassed]
    | _ => simp [isPassed, way]
  · exact h

/-- The whole run ends, and the machine lists what the reader lists, without an error that ends the
run. -/
theorem keeps_settle {s : State} {o : Out} (h : KeepsErrors s) (inStep : InStep s)
    (mode : s.mode = .out o) (stack : s.stack = []) :
    follow (fun before e _ _ => isFair before e) (s.settle o).trace = true := by
  obtain ⟨told, quiet⟩ := h
  have told : Told s o.errors := by simpa [TellsAll, mode, Mode.errors] using told
  have accounts := told.accounts
  rw [stack] at accounts
  suffices ∀ primary, isListed (read s.trace).reachEnd (.settled primary s.errors) = true →
      isPassed (read s.trace).reachEnd (.settled primary s.errors) = true →
      follow (fun before e _ _ => isFair before e)
        (s.trace ++ [.settled primary s.errors]) = true from by
    have errors := reachEnd_errors (read s.trace)
    have canceled := reachEnd_canceled (read s.trace)
    unfold State.settle
    refine this _ ?_ ?_
    all_goals
      cases o with
      | value v =>
        rcases (by simpa [InStep, mode] using inStep : (Mid s .runs [] ∧ _) ∨ _) with
          ⟨mid, _⟩ | ⟨_, _, no, _⟩
        · have layers : (read s.trace).layers = [] := by
            simpa [stack, layersOf] using mid.at_.2
          have lag := reachEnd_of_open (now := read s.trace) (by simp [layers])
            (.inr (by simp [layers]))
          rw [lag]
          simp [isListed, isPassed, mid.at_.1, Now.exit, accounts.settle]
        · simp [stack] at no
      | thrown no e =>
        have mid : Mid s (.throws no e) [no] := by simpa [InStep, mode] using inStep
        have layers : (read s.trace).layers = [] := by
          simpa [stack, layersOf] using mid.at_.2
        have lag := reachEnd_of_open (now := read s.trace) (by simp [layers])
          (.inr (by simp [layers]))
        have rest := (accounts.drop (gone := [(no, e)]) (keep := fun e => e.1 ≠ no)
          (by simp)).settle
        rw [lag]
        cases aborted : s.aborted <;>
          simp only [isListed, isPassed, mid.at_.1, mid.canceled, aborted, Now.exit, Now.forget,
            isAbortOf_eq] <;> simp_all <;> exact .inr rfl
      | leave x =>
        have leaving : Leaving s x := by simpa [InStep, mode] using inStep
        have way := leaving.leaves.1
        cases x <;> simp [isListed, isPassed, way, Now.exit, errors, accounts.settle]
  intro primary listed passed
  rw [follow_snoc (fun before e _ => isFair before e), told.fair]
  exact fair_of passed ⟨listed, rfl⟩

/-- The trace is right after any number of steps, and until the run settles, `KeepsErrors` holds. -/
structure Lasts (s : State) : Prop where
  fair : follow (fun before e _ _ => isFair before e) s.trace = true
  keeps : s.mode ≠ .settled → KeepsErrors s

theorem lasts_step {s : State} (h : Lasts s) (inStep : InStep s) (caught : KeepsCaught s)
    (i : Input) : Lasts (step i s) := by
  suffices s.mode ≠ .settled →
      follow (fun before e _ _ => isFair before e) (step i s).trace = true ∧
      ((step i s).mode ≠ .settled → KeepsErrors (step i s)) by
    by_cases settled : s.mode = .settled
    · rw [step, settled]; exact h
    · exact ⟨(this settled).1, (this settled).2⟩
  intro runs
  have keeps := keeps_hear (h.keeps runs) i.cancel
  have both {s' : State} (k : KeepsErrors s') :
      follow (fun before e _ _ => isFair before e) s'.trace = true ∧
        (s'.mode ≠ .settled → KeepsErrors s') := ⟨k.1.fair, fun _ => k⟩
  have mode_ := (State.hear_same s i.cancel).1
  have stack_ := (State.hear_same s i.cancel).2.1
  unfold step
  split
  · rename_i settled; exact absurd settled runs
  · rename_i p mode
    unfold InStep at inStep
    rw [mode] at inStep
    obtain ⟨_, stack, mid⟩ := inStep
    have told : Told (s.hear i.cancel) [] := by
      have := keeps.1; unfold TellsAll at this; rwa [mode_, mode] at this
    split
    · exact both (keeps_look (o := .value 0) told
        ⟨State.mid_hear mid i.cancel, by rw [stack_, stack]; rfl⟩ keeps.2)
    · have := (h.keeps runs).1
      unfold TellsAll at this
      rw [mode] at this
      exact both ⟨(this.easy (e := .start) (easy_of_way mid.at_.1 (.inl rfl)) rfl).of (.refl _),
        quiet_emit (h.keeps runs).2⟩
  · rename_i p mode
    unfold InStep at inStep
    rw [mode] at inStep
    have told := keeps.1
    unfold TellsAll at told
    rw [mode_, mode] at told
    exact both (keeps_begin told keeps.2 (State.mid_hear inStep.1 i.cancel)
      (by rw [stack_]; exact inStep.2) _ p)
  · rename_i id opens mode
    unfold InStep at inStep
    rw [mode] at inStep
    have told := keeps.1
    unfold TellsAll at told
    rw [mode_, mode] at told
    exact both (keeps_answer told keeps.2 (State.mid_hear inStep.1 i.cancel)
      (by rw [stack_]; exact inStep.2) (mode_.trans mode) _)
  · rename_i o mode
    have inStep' := State.inStep_hear inStep (by simp [mode]) i.cancel
    have mode' := mode_.trans mode
    dsimp only
    split
    · rename_i stack
      exact ⟨keeps_settle keeps inStep' mode' stack, fun no => absurd rfl no⟩
    · rename_i f k stack
      exact both (keeps_pass inStep' keeps (keepsCaught_hear caught i.cancel) mode' stack)

theorem lasts_run (p : Prog) (world : List Input) : Lasts (run p world) := by
  suffices ∀ (world : List Input) (s : State), Lasts s → InStep s → KeepsCaught s →
      Lasts (world.foldl (fun s i => step i s) s) from
    this world (start p) ⟨rfl, fun _ => ⟨⟨rfl, .nothing⟩, by simp [State.isQuiet, Now.isQuiet,
      read, start]⟩⟩ (inStep_run p []) (keepsCaught_run p [])
  intro world
  induction world with
  | nil => exact fun _ h _ _ => h
  | cons i world ih =>
    exact fun s h inStep caught => ih _ (lasts_step h inStep caught i) (inStep_step inStep i)
      (keepsCaught_step caught i)

/-- C4. No error is passed over, except in a plain `finally`. The exit lists the errors that the
library caught and that nothing else stands for, in the order in which it caught them. A stop
leaves no cleanup of the library, and each announced stop is reported. -/
theorem noErrorIsLost_always : C4 :=
  have parts (p : Prog) (world : List Input) := (follow_isFair _).mp (lasts_run p world).fair
  ⟨fun p world => (parts p world).1, fun p world => (parts p world).2.1,
    fun p world => (parts p world).2.2, reportsStops_always⟩

end Cringle.Tracked
