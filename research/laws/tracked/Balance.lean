import Ledger
import ReaderMatches
/-! The proof of C2b, from the ledger of Ledger.lean. Every rule of the machine keeps it. -/
namespace Cringle.Tracked

/-! ## The invariant -/

/-- While an open waits, its number is no resource yet, and its scope is the nearest one. -/
def OpenWaits (s : State) : Prop := ∀ step scope release,
  s.mode = .wait step (some (scope, release)) →
    step < s.fresh ∧ step ∉ opened s.trace ∧ nearestScope (layersOf s.stack) = some scope

/-- The invariant between two steps. -/
structure Kept (s : State) : Prop where
  ledger : Ledger s.trace s.fresh (scopesOf s.stack)
  waits : OpenWaits s

/-! ## Rules that leave the ledger alone -/

/-- From `s` to `s'`, only neutral events happen, no scope opens or ends or changes, and nobody
starts to wait. -/
structure Still (s s' : State) : Prop where
  grows : ∃ more, s'.trace = s.trace ++ more ∧ more.all isNeutral = true
  scopes : scopesOf s'.stack = scopesOf s.stack
  fresh : s.fresh ≤ s'.fresh
  idle : Idle s → Idle s'

theorem Still.trans {a b c : State} (h : Still a b) (h' : Still b c) : Still a c := by
  obtain ⟨⟨m, t, q⟩, k, f, i⟩ := h
  obtain ⟨⟨m', t', q'⟩, k', f', i'⟩ := h'
  exact ⟨⟨m ++ m', by simp [t, t'], by simp [q, q']⟩, k'.trans k, Nat.le_trans f f', i' ∘ i⟩

theorem Still.of {s s' : State} (more : Trace) (trace : s'.trace = s.trace ++ more)
    (quiet : more.all isNeutral = true) (q : Quiet s s')
    (scopes : scopesOf s'.stack = scopesOf s.stack := by rfl) : Still s s' :=
  ⟨⟨more, trace, quiet⟩, scopes, q.fresh, q.idle⟩

theorem Kept.still {s s' : State} (h : Kept s) (idle : Idle s) (q : Still s s') : Kept s' := by
  obtain ⟨⟨more, trace, quiet⟩, scopes, fresh, idle'⟩ := q
  refine ⟨?_, fun step scope release wait => absurd wait (idle' idle step _)⟩
  rw [trace, scopes]
  exact h.ledger.neutral more quiet fresh

namespace State

theorem still_emit (s : State) {es : List Event} (h : es.all isNeutral = true)
    (calm : es.all isCalm = true) : Still s (s.emit es) := .of es rfl h (s.quiet_emit calm)

theorem still_notice (s : State) (no : Nat) : Still s (s.notice no) := by
  have q := s.quiet_notice no
  unfold notice at *
  split
  · exact .of [] (by simp) rfl (.refl s)
  · rename_i new
    rw [ite_eq_right new] at q
    exact .of [.noticed no] rfl rfl q

theorem still_note (s : State) (es : List (Nat × Err)) : Still s (s.note es) := by
  suffices ∀ s : State, Still s (es.foldl (fun s e => s.notice e.1) s) by
    obtain ⟨a, b, c, d⟩ := this s
    exact ⟨a, b, c, d⟩
  induction es with
  | nil => exact fun s => .of [] (by simp) rfl (.refl s)
  | cons e es ih => exact fun s => (s.still_notice e.1).trans (ih _)

theorem still_leave (s : State) (x : Exit) : Still s (s.leave x) :=
  .of [] (by simp [leave]) rfl (s.quiet_leave x)

theorem still_throw (s : State) (e : Err) (by_ : By) : Still s (s.throw e by_) :=
  .of [.raised s.fresh e by_] rfl rfl (s.quiet_throw e by_)

theorem still_report (s : State) (x : Exit) (e : Err) :
    Still s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) := by
  refine Still.trans ?_ ((still_note _ _).trans (still_leave _ x))
  exact ⟨⟨[_], rfl, rfl⟩, rfl, Nat.le_succ _, id⟩

theorem still_look (s : State) (o : Out) : Still s (s.look o) := by
  unfold look
  split
  · exact (s.still_emit rfl rfl).trans (still_leave _ _)
  · exact (s.still_emit rfl rfl).trans (still_leave _ _)
  · exact .of [] (by simp) rfl (s.quiet_mode s.stack (by simp))

theorem still_push (s : State) (f : Frame) (p : Prog)
    (h : scopesOf (f :: s.stack) = scopesOf s.stack) :
    Still s (s.push f p) := .of [] (by simp [push, go]) rfl (s.quiet_push f p) h

theorem still_enter (s : State) (kind : Kind) (frame : Id → Frame) (p : Prog)
    (h : scopesOf (frame s.fresh :: s.stack) = scopesOf s.stack) :
    Still s (s.enter kind frame p) :=
  .of [.enter s.fresh kind] rfl rfl (s.quiet_enter kind frame p) h

theorem still_stop (s : State) (reason : Stop) : Still s (s.stop reason) := by
  unfold stop
  dsimp only
  split
  · exact s.still_report _ _
  · exact (s.still_emit rfl rfl).trans (still_leave _ _)
  · exact (s.still_emit rfl rfl).trans (still_leave _ _)
  · exact s.still_throw _ _

theorem still_unanswered (s : State) : Still s s.unanswered := by
  cases free : isFree s.stack with
  | false => rw [unanswered_inside free]; exact s.still_throw _ _
  | true =>
    rw [unanswered_free free]
    unfold start
    split
    · exact s.still_report _ _
    · exact s.still_look _
    · exact (s.still_throw _ _).trans (still_leave _ _)
    · simp_all

theorem still_ask (s : State) (key : Nat) (v : Val) : Still s (s.ask key v) := by
  unfold ask
  dsimp only
  split
  · exact s.still_report _ _
  · exact (s.still_emit rfl rfl).trans (still_push _ _ _ rfl)
  · exact s.still_unanswered

theorem still_endBlock (s : State) (out : Out) : Still s (s.endBlock out) := by
  unfold endBlock
  split
  · exact s.still_report _ _
  · exact (s.still_note _).trans (still_report _ _ _)
  · exact s.still_look _

theorem still_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    Still s (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (s.still_note _).trans (still_look _ _)
    · exact (s.still_throw _ _).trans (still_endBlock _ _)
  · exact s.still_endBlock _

/-- The cleanup of `ensuring` releases nothing. -/
theorem still_tidy (s : State) (id : Id) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) (none : ∀ job ∈ owed, job.resource = none) :
    Still s (s.tidy id .ensuring owed out errors) := by
  unfold tidy
  split
  · exact (s.still_emit rfl rfl).trans (still_finish _ _ _)
  · rename_i job rest
    rw [none job List.mem_cons_self]
    exact (s.still_emit rfl rfl).trans (still_push _ _ _ rfl)

theorem scopesOf_remember (x : Exit) (k : Stack) : scopesOf (remember x k) = scopesOf k := by
  induction k with
  | nil => rfl
  | cons f k ih => cases f <;> simp_all [remember, scopesOf]

theorem still_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    Still s (s.endFinally id out tail result) := by
  have q := s.quiet_endFinally id out tail result
  unfold endFinally at *
  cases result <;> cases tail <;> cases out <;>
    first
      | exact .of [_] rfl rfl q
      | exact .of [_] rfl rfl q (scopesOf_remember _ _)

theorem still_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) : Still s (s.recovered id reason pick next) := by
  unfold recovered
  dsimp only
  refine (s.still_emit (es := [.closed id]) rfl rfl).trans ?_
  split
  · exact (still_throw _ _ _).trans (still_endBlock _ _)
  · exact still_report _ _ _
  · exact still_look _ _
  · exact still_enter _ _ _ _ rfl

theorem still_hear (s : State) (cancel : Option Err) : Still s (s.hear cancel) := by
  have q := s.quiet_hear cancel
  unfold hear at *
  split at q
  · exact .of [_] rfl rfl q
  · exact .of [] (by simp) rfl q

theorem still_pass {s : State} (o : Out) {f : Frame} (sound : isSound (f :: s.stack) = true)
    (noScope : ∀ id owed, f ≠ .guard id .scope owed ∧
      ∀ out errors, f ≠ .cleaning id .scope owed out errors) : Still s (s.pass o f) := by
  have on : Still s { s with mode := .out o } :=
    .of [] (by simp) rfl (s.quiet_mode s.stack (by simp))
  have left (id : Id) (kind : Kind) (h : isNeutral (.left id kind .finished) = true) :
      Still s (State.emit { s with mode := .out o } [.left id kind .finished]) :=
    on.trans (still_emit _ (by simpa using h) rfl)
  cases f with
  | next k => cases o <;> first
      | exact on
      | exact .of [] (by simp [pass, go]) rfl (s.quiet_mode _ (by simp))
  | tryCatch next => cases o <;> first
      | exact on
      | exact (s.still_emit rfl rfl).trans
          (.of [] (List.append_nil _).symm rfl (quiet_mode _ _ (by simp)))
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Still s (if to = some id then _ else _)
        split
        · exact s.still_recovered _ _ _ _
        · exact left _ _ rfl
      | _ => exact left _ _ rfl
    | _ => exact left _ _ rfl
  | handle id => exact left _ _ rfl
  | replacement id => exact left _ _ rfl
  | callee id => exact left _ _ rfl
  | clause id => cases o <;> first
      | exact (s.still_emit rfl rfl).trans (still_look _ _)
      | exact on.trans (still_emit _ rfl rfl)
  | tryFinally id cleanup tail => exact (s.still_emit rfl rfl).trans (still_push _ _ _ rfl)
  | inFinally id out tail => exact s.still_endFinally _ _ _ _
  | closedCallee x => cases o <;> first | exact on | exact s.still_leave _
  | closer x => cases o <;> first
      | exact s.still_leave _
      | exact (s.still_note _).trans (still_leave _ _)
  | guard id kind owed =>
    cases kind with
    | «scope» => exact absurd rfl (noScope id owed).1
    | «ensuring» =>
      match owed, sound with
      | [⟨none, run⟩], _ =>
        have nothing : ∀ job ∈ [Job.mk none run], job.resource = none := by simp
        cases o with
        | thrown no e =>
          exact (s.still_notice no).trans ((still_emit _ rfl rfl).trans
            (still_tidy _ _ _ _ _ nothing))
        | _ =>
          exact (s.still_emit (es := [.clean id .ensuring _]) rfl rfl).trans
            (still_tidy _ _ _ _ _ nothing)
    | _ => simp [isSound] at sound
  | cleaning id kind owed out errors =>
    cases kind with
    | «scope» => exact absurd rfl ((noScope id owed).2 out errors)
    | «ensuring» =>
      obtain rfl : owed = [] := by simp_all [isSound]
      have none (job : Job) (m : job ∈ []) : job.resource = none := absurd m List.not_mem_nil
      cases o with
      | thrown no e =>
        cases out with
        | value v => exact (s.still_notice no).trans (still_tidy _ id [] _ _ none)
        | thrown no' e' =>
          exact (s.still_note [(no, e)]).trans (still_tidy _ id [] (.thrown no' e') errors none)
        | leave x =>
          exact (s.still_note [(no, e)]).trans (still_tidy _ id [] (.leave x) errors none)
      | _ =>
        cases out with
        | value v => exact s.still_tidy id [] (.value v) errors none
        | thrown no' e' => exact s.still_tidy id [] (.thrown no' e') errors none
        | leave x => exact s.still_tidy id [] (.leave x) errors none
    | _ => simp [isSound, Kind.isLibrarys] at sound

/-! ## The rules that touch the ledger -/

/-- A scope that cleans up releases its newest resource, or ends. -/
theorem kept_tidy {s : State} {id : Id} {owed : List Job} {out : Out} {errors : List (Nat × Err)}
    (h : Ledger s.trace s.fresh ((id, owed.filterMap (·.resource)) :: scopesOf s.stack))
    (resources : owed.all (·.resource.isSome) = true) (idle : Idle s)
    (cleans : ∃ out failed below, (read s.trace).layers = .cleaning id .scope out failed :: below) :
    Kept (s.tidy id .scope owed out errors) := by
  obtain ⟨_, _, _, cleans⟩ := cleans
  unfold tidy
  cases owed with
  | nil =>
    have closed : Kept (s.emit [.left id .scope .finished]) :=
      ⟨h.close .finished, fun step _ _ wait => absurd wait (idle step _)⟩
    exact closed.still idle (still_finish _ _ _)
  | cons job rest =>
    obtain ⟨r, has⟩ := Option.isSome_iff_exists.mp (by simp_all : job.resource.isSome)
    rw [List.filterMap_cons_some has] at h
    obtain ⟨resource, _⟩ := job
    dsimp only at has
    subst has
    exact ⟨h.release cleans, fun step _ _ wait => by simp [push, go] at wait⟩

theorem layers_notice (s : State) (no : Nat) :
    (read (s.notice no).trace).layers = (read s.trace).layers := by
  unfold notice
  split
  · rfl
  · rw [read_emit]
    show ((read s.trace).notice no).layers = _
    unfold Now.notice
    split <;> rfl

/-- A scope gets an outcome: its body is over, or one of its releases is. -/
theorem kept_scope {s : State} {o : Out} {f : Frame} {k : Stack} {id : Id} {owed : List Job}
    (h : Kept s) (inStep : InStep s) (mode : s.mode = .out o) (stack : s.stack = f :: k)
    (isScope : f = .guard id .scope owed ∨ ∃ out errors, f = .cleaning id .scope owed out errors) :
    Kept ({ s with stack := k }.pass o f) := by
  have idle : Idle { s with stack := k } := by simp [Idle, mode]
  have ledger : Ledger s.trace s.fresh ((id, owed.filterMap (·.resource)) :: scopesOf k) := by
    have := h.ledger
    rw [stack] at this
    rcases isScope with rfl | ⟨_, _, rfl⟩ <;> exact this
  have sound : isSound (f :: k) = true ∧ (∀ out errors, f = .cleaning id .scope owed out errors →
      ∃ out failed below, (read s.trace).layers = .cleaning id .scope out failed :: below) := by
    have ofMid {way : Way} {numbers : List Nat} (mid : Mid s way numbers) :
        isSound (f :: k) = true ∧ (∀ out errors, f = .cleaning id .scope owed out errors →
          ∃ out failed below, (read s.trace).layers = .cleaning id .scope out failed :: below) := by
      refine ⟨stack ▸ mid.sound, ?_⟩
      rintro out errors rfl
      obtain ⟨top, rest, layers, plainly, _⟩ := layers_cons (mid.at_.2.trans (congrArg _ stack))
      obtain ⟨failed, rfl, _⟩ := plainly_cleaning plainly
      exact ⟨out, failed, rest, layers⟩
    unfold InStep at inStep
    rw [mode] at inStep
    cases o with
    | value v =>
      rcases inStep with ⟨mid, _⟩ | ⟨x, k', stack', _⟩
      · exact ofMid mid
      · rw [stack] at stack'
        rcases isScope with rfl | ⟨_, _, rfl⟩ <;> simp at stack'
    | thrown no e => exact ofMid inStep
    | leave x =>
      refine ⟨stack ▸ inStep.sound, ?_⟩
      rintro out errors rfl
      have down := inStep.down
      simp [stack, goesDown] at down
  have resources : owed.all (·.resource.isSome) = true := by
    have := sound.1
    rcases isScope with rfl | ⟨_, _, rfl⟩ <;> simp_all [isSound]
  -- The library may catch the error first. That leaves the ledger alone.
  have tidies {s' : State} (q : Still { s with stack := k } s')
      (cleans : ∃ out failed below,
        (read s'.trace).layers = .cleaning id .scope out failed :: below)
      (out : Out) (errors : List (Nat × Err)) : Kept (s'.tidy id .scope owed out errors) := by
    obtain ⟨⟨more, trace, quiet⟩, scopes, fresh, idle'⟩ := q
    refine kept_tidy ?_ resources (idle' idle) cleans
    rw [trace, scopes]
    exact ledger.neutral more quiet fresh
  rcases isScope with rfl | ⟨out, errors, rfl⟩
  · have cleans (s' : State) : ∃ out failed below,
        (read (s'.emit [.clean id .scope (why o)]).trace).layers =
          .cleaning id .scope out failed :: below := by
      rw [read_emit]; exact ⟨_, _, _, rfl⟩
    cases o with
    | thrown no e => exact tidies ((still_notice _ no).trans (still_emit _ rfl rfl)) (cleans _) _ _
    | _ => exact tidies (still_emit _ rfl rfl) (cleans _) _ _
  · have cleans := sound.2 out errors rfl
    have noticed (no : Nat) : ∃ out failed below,
        (read (State.notice { s with stack := k } no).trace).layers =
          .cleaning id .scope out failed :: below := by
      rw [layers_notice]; exact cleans
    have refl : Still { s with stack := k } { s with stack := k } := .of [] (by simp) rfl (.refl _)
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact tidies (still_notice _ no) (noticed no) _ _
      | _ => exact tidies (still_note _ [(no, e)]) (noticed no) _ _
    | _ => cases out <;> exact tidies refl cleans _ errors

theorem kept_pass {s : State} {o : Out} {f : Frame} {k : Stack} (h : Kept s) (inStep : InStep s)
    (sound : isSound s.stack = true) (mode : s.mode = .out o) (stack : s.stack = f :: k) :
    Kept ({ s with stack := k }.pass o f) := by
  by_cases isScope : ∃ id owed, f = .guard id .scope owed ∨
      ∃ out errors, f = .cleaning id .scope owed out errors
  · obtain ⟨id, owed, isScope⟩ := isScope
    exact kept_scope h inStep mode stack isScope
  · have noScope : ∀ id owed, f ≠ .guard id .scope owed ∧
        ∀ out errors, f ≠ .cleaning id .scope owed out errors := fun id owed =>
      ⟨fun same => isScope ⟨id, owed, .inl same⟩,
        fun out errors same => isScope ⟨id, owed, .inr ⟨out, errors, same⟩⟩⟩
    have scopes : scopesOf (f :: k) = scopesOf k := by
      cases f with
      | guard id kind owed => cases kind <;> first | rfl | exact absurd rfl (noScope _ _).1
      | cleaning id kind owed out errors =>
        cases kind <;> first | rfl | exact absurd rfl ((noScope _ _).2 _ _)
      | _ => rfl
    have idle : Idle { s with stack := k } := by simp [Idle, mode]
    have popped : Kept { s with stack := k } :=
      ⟨by have := h.ledger; rw [stack, scopes] at this; exact this,
        fun step _ _ wait => absurd wait (idle step _)⟩
    exact popped.still idle (still_pass o (stack ▸ sound) noScope)

/-! ## Code runs -/

/-- A layer of a scope that is open is a frame that can own. -/
theorem scopesOf_own {scope r : Id} {job : Job} (resource : job.resource = some r) {k : Stack}
    (isOpen : .body scope .scope ∈ layersOf k) (once : ((scopesOf k).map (·.1)).Nodup) :
    ∃ before owed after, scopesOf k = before ++ (scope, owed) :: after ∧
      scopesOf (own scope job k) = before ++ (scope, r :: owed) :: after := by
  have absent (k : Stack) (no : scope ∉ (scopesOf k).map (·.1)) :
      scopesOf (own scope job k) = scopesOf k := by
    induction k with
    | nil => rfl
    | cons f k ih =>
      cases f with
      | guard id kind owed =>
        cases kind <;> simp_all [own, scopesOf]
        rw [ite_eq_right fun same => no.1 (Eq.symm same)]
      | cleaning id kind => cases kind <;> simp_all [own, scopesOf]
      | _ => simp_all [own, scopesOf]
  have marks (k : Stack) : .body scope .scope ∉ markOf k := by unfold markOf; split <;> simp
  induction k with
  | nil => simp [layersOf] at isOpen
  | cons f k ih =>
    have more (entry : Id × List Id) (isOpen : .body scope .scope ∈ layersOf k)
        (once : ((scopesOf k).map (·.1)).Nodup) : ∃ before owed after,
        entry :: scopesOf k = before ++ (scope, owed) :: after ∧
        entry :: scopesOf (own scope job k) = before ++ (scope, r :: owed) :: after := by
      obtain ⟨before, owed, after, old, new⟩ := ih isOpen once
      exact ⟨entry :: before, owed, after, by simp [old], by simp [new]⟩
    cases f with
    | guard id kind owed =>
      cases kind with
      | «scope» =>
        have parts := List.nodup_cons.mp once
        by_cases same : id = scope
        · subst same
          refine ⟨[], owed.filterMap (·.resource), scopesOf k, rfl, ?_⟩
          have rest := absent k parts.1
          simp only [own] at rest
          simp [own, scopesOf, resource, rest]
        · have isOpen : .body scope .scope ∈ layersOf k := by
            simpa [layersOf, Ne.symm same] using isOpen
          simpa [own, scopesOf, same] using more (id, owed.filterMap (·.resource)) isOpen parts.2
      | _ => exact ih (by simpa [layersOf] using isOpen) once
    | cleaning id kind owed =>
      have below : .body scope .scope ∈ layersOf k := by simpa [layersOf] using isOpen
      cases kind with
      | «scope» => exact more _ below (List.nodup_cons.mp once).2
      | _ => exact ih below once
    | callee id => exact ih (by simpa [layersOf, marks] using isOpen) once
    | _ => exact ih (by simpa [layersOf] using isOpen) once

theorem isOpen_of_nearest {scope : Id} {layers : List Layer}
    (nearest : nearestScope layers = some scope) : .body scope .scope ∈ layers := by
  have sub (hidden : Option Id) (layers : List Layer) :
      ∀ layer ∈ visible hidden layers, layer ∈ layers := by
    induction layers generalizing hidden with
    | nil => simp [visible]
    | cons top rest ih =>
      intro layer m
      unfold visible at m
      split at m
      · exact List.mem_cons_of_mem _ (ih _ _ m)
      · exact List.mem_cons_of_mem _ (ih _ _ m)
      · exact List.mem_cons_of_mem _ (ih _ _ m)
      · rcases List.mem_cons.mp m with rfl | m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ _ m)
  rw [nearestScope_eq] at nearest
  obtain ⟨layer, m, isScope⟩ := List.exists_of_findSome?_eq_some nearest
  unfold Layer.scope at isScope
  split at isScope
  · obtain rfl := Option.some.inj isScope
    exact sub _ _ _ m
  · simp at isScope

/-- The nearest scope takes over a new resource. -/
theorem ledger_own {t : Trace} {k : Stack} {fresh fresh' scope r : Id} {job : Job}
    (h : Ledger t fresh (scopesOf k)) (reads : (read t).layers.map Layer.plainly = layersOf k)
    (nearest : nearestScope (layersOf k) = some scope) (resource : job.resource = some r)
    (new : r ∉ opened t) (used : r < fresh') (later : fresh ≤ fresh') :
    Ledger (t ++ [.owned r scope]) fresh' (scopesOf (own scope job k)) := by
  obtain ⟨before, owed, after, old, new_⟩ :=
    scopesOf_own resource (isOpen_of_nearest nearest) h.scopesOnce
  rw [new_]
  rw [old] at h
  exact h.own new used later (by rw [← nearestScope_plainly, reads, nearest])

theorem kept_reserve {s : State} (h : Kept s) (idle : Idle s) (sound : isSound s.stack = true)
    {next : Id → State}
    (goes : ∀ scope, nearestScope (layersOf s.stack) = some scope → Kept (next scope)) :
    Kept (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact h.still idle (s.still_report _ _)
  · rename_i id kind owed _ found
    obtain ⟨id', owed', same, nearest⟩ := visible_of_found (by
      intro f
      cases f with
      | guard id kind owed => cases kind <;> simp
      | _ => simp) sound found
    obtain ⟨rfl, _⟩ := Frame.guard.inj same
    exact goes id nearest
  · exact h.still idle s.still_unanswered

theorem kept_start {s : State} (h : Kept s) (idle : Idle s) (breaks : Option Err)
    (opens : Option (Id × (Val → Prog)))
    (nearest : ∀ scope release, opens = some (scope, release) →
      nearestScope (layersOf s.stack) = some scope) : Kept (s.start breaks opens) := by
  unfold start
  split
  · exact h.still idle (s.still_report _ _)
  · exact h.still idle (s.still_look _)
  · exact h.still idle ((s.still_throw _ _).trans (still_leave _ _))
  · refine ⟨h.ledger.neutral [_] rfl (Nat.le_succ _), ?_⟩
    intro step scope release wait
    obtain ⟨rfl, same⟩ := Mode.wait.inj wait
    refine ⟨Nat.lt_succ_self _, ?_, nearest scope release same⟩
    intro m
    obtain ⟨e, m, is⟩ := List.mem_filterMap.mp m
    rcases List.mem_append.mp m with m | m
    · cases e <;> simp at is
      subst is
      exact Nat.lt_irrefl _ (h.ledger.ownersUsed _ _ m).1
    · obtain rfl := List.mem_singleton.mp m
      simp at is

theorem kept_begin {s : State} (h : Kept s) (idle : Idle s) (mid : Mid s .runs [])
    (breaks : Option Err) (p : Prog) : Kept (s.begin breaks p) := by
  have enters (kind : Kind) (frame : Id → Frame) (body : Prog)
      (same : scopesOf (frame s.fresh :: s.stack) = scopesOf s.stack) :
      Kept (s.enter kind frame body) := h.still idle (s.still_enter kind frame body same)
  cases p with
  | host => exact kept_start h idle breaks none (by simp)
  | acquire release =>
    refine kept_reserve h idle mid.sound fun scope nearest => kept_start h idle breaks _ ?_
    rintro _ _ same
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj same)
    exact nearest
  | finalizer cleanup =>
    refine kept_reserve h idle mid.sound fun scope nearest => ⟨?_, by
      intro _ _ _ wait; simp [finalize, emit] at wait⟩
    refine ledger_own h.ledger mid.at_.2 nearest rfl ?_ (Nat.lt_succ_self _) (Nat.le_succ _)
    intro m
    obtain ⟨e, m, is⟩ := List.mem_filterMap.mp m
    cases e <;> simp at is
    subst is
    exact Nat.lt_irrefl _ (h.ledger.ownersUsed _ _ m).1
  | ret v => exact h.still idle (.of [] (by simp [begin]) rfl (s.quiet_mode s.stack (by simp)))
  | code label =>
    exact h.still idle (.of [.code label] rfl rfl
      ((s.quiet_mode s.stack (mode := .out (.value 0)) (by simp)).trans (quiet_emit _ rfl)))
  | raise e => exact h.still idle (s.still_throw _ _)
  | stop reason => exact h.still idle (s.still_stop _)
  | ask key v => exact h.still idle (s.still_ask _ _)
  | bind | tryCatch | «forever» => exact h.still idle (s.still_push _ _ rfl)
  | «scoped» body =>
    refine ⟨?_, by intro _ _ _ wait; simp [begin, enter, push, go] at wait⟩
    exact (h.ledger.open_).neutral [.enter s.fresh .scope] rfl (Nat.le_refl _)
  | call | handle | recover | tryFinally | ensuring =>
    simp only [begin]
    refine enters _ _ _ ?_
    rfl

/-- The host answers. An open hands its resource to the scope that the machine reserved. -/
theorem kept_answer {s : State} {step : Id} {opens : Option (Id × (Val → Prog))} (h : Kept s)
    (mid : Mid s (.waits step) []) (wait : s.mode = .wait step opens) (reply : Reply) :
    Kept (s.answer step opens reply) := by
  have idles {s : State} (o : Out) (l : Ledger s.trace s.fresh (scopesOf s.stack)) :
      Kept (s.look o) := by
    have q := s.still_look o
    obtain ⟨⟨more, trace, quiet⟩, scopes, fresh, _⟩ := q
    refine ⟨?_, fun step _ _ wait => absurd wait (idle_look s o step _)⟩
    rw [trace, scopes]
    exact l.neutral more quiet fresh
  have ended (reply : Reply) : Ledger (s.emit [.ended step reply]).trace s.fresh
      (scopesOf s.stack) := h.ledger.neutral [_] rfl (Nat.le_refl _)
  cases reply with
  | pending => exact h
  | ok v =>
    cases opens with
    | none => exact idles _ (ended _)
    | some pair =>
      obtain ⟨scope, release⟩ := pair
      obtain ⟨used, new, nearest⟩ := h.waits step scope release wait
      refine idles _ (ledger_own (ended (.ok v)) ?_ nearest rfl ?_ used (Nat.le_refl _))
      · rw [read_emit]; exact mid.at_.2
      · simpa [emit, opened] using new
  | fail e =>
    have throws : Ledger ((s.emit [.ended step (.fail e)]).throw e .host).trace (s.fresh + 1)
        (scopesOf s.stack) := (ended (.fail e)).neutral [_] rfl (Nat.le_succ _)
    unfold answer
    dsimp only
    split
    · split
      · exact idles _ (ended _)
      · exact idles _ throws
    · exact ⟨throws, fun step _ _ wait => absurd wait (idle_throw _ _ _ step _)⟩

theorem kept_hear {s : State} (h : Kept s) (cancel : Option Err) : Kept (s.hear cancel) := by
  obtain ⟨mode, stack, _, fresh⟩ := hear_same s cancel
  obtain ⟨⟨more, trace, quiet⟩, scopes, _, _⟩ := s.still_hear cancel
  refine ⟨?_, fun step scope release wait => ?_⟩
  · rw [trace, scopes, fresh]
    exact h.ledger.neutral more quiet (Nat.le_refl _)
  · obtain ⟨used, new, nearest⟩ := h.waits step scope release (mode ▸ wait)
    refine ⟨fresh ▸ used, ?_, stack ▸ nearest⟩
    unfold hear
    split <;> simpa [emit, opened] using new

end State

/-! ## Every run -/

theorem kept_step {s : State} (h : Kept s) (inStep : InStep s) (i : Input) : Kept (step i s) := by
  have heard := State.kept_hear h i.cancel
  have reads := fun ready => State.inStep_hear inStep ready i.cancel
  obtain ⟨mode, stack, _⟩ := State.hear_same s i.cancel
  unfold step
  split
  · exact h
  · rename_i p ready
    have idle : Idle s := by simp [Idle, ready]
    split
    · exact heard.still (by simp [Idle, mode, ready]) (State.still_look _ _)
    · exact h.still idle (.of [.start] rfl rfl ((s.quiet_mode s.stack (mode := .run p)
        (by simp)).trans (State.quiet_emit _ rfl)))
  · rename_i p run
    have reads := reads (by simp [run])
    rw [run] at mode
    simp only [InStep, mode] at reads
    exact State.kept_begin heard (by simp [Idle, mode]) reads.1 _ _
  · rename_i id opens wait
    have reads := reads (by simp [wait])
    rw [wait] at mode
    simp only [InStep, mode] at reads
    exact State.kept_answer heard reads.1 mode _
  · rename_i o out
    have reads := reads (by simp [out])
    rw [out] at mode
    dsimp only
    split
    · rename_i ended
      refine ⟨?_, by intro _ _ _ wait; simp [State.settle, State.emit] at wait⟩
      have ledger := heard.ledger
      rw [ended] at ledger
      have settled := ledger.settle
      simp only [State.settle, State.emit, ended]
      exact settled _ _
    · rename_i f k stack
      exact State.kept_pass heard reads reads.isSound mode stack

theorem kept_run (p : Prog) (world : List Input) : Kept (run p world) := by
  have from_ : ∀ s, Kept s → InStep s → Kept (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun s h _ => h
    | cons i rest ih => exact fun s h reads => ih _ (kept_step h reads i) (inStep_step reads i)
  refine from_ _ ⟨?_, by intro _ _ _ wait; simp [start] at wait⟩ (inStep_run p [])
  constructor <;> simp [start, scopesOf, releasesInOrder, atEach, opened, attempts]

/-- What the stack still owes is what its scopes owe. `ensuring` owes no resource. -/
theorem held_eq {k : Stack} (sound : isSound k = true) :
    held k = (scopesOf k).flatMap (·.2) := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    have ih := ih (isSound_tail sound)
    unfold held at ih ⊢
    rw [List.flatMap_cons, ih]
    cases f with
    | guard id kind owed =>
      cases kind with
      | «scope» => rfl
      | «ensuring» => match owed, sound with | [⟨none, _⟩], _ => rfl
      | _ => simp [isSound] at sound
    | cleaning id kind owed =>
      cases kind with
      | «scope» => rfl
      | «ensuring» => obtain rfl : owed = [] := by simp_all [isSound]
                      rfl
      | _ => simp [isSound, Kind.isLibrarys] at sound
    | _ => rfl

/-- C2b. Each resource belongs to the nearest scope that the code can see. Its release has
started once or is still owed, scopes release newest first, and an ended scope owes nothing. -/
theorem balanced_always : C2b := by
  intro p world
  have h := (kept_run p world).ledger
  refine ⟨h.inOrder, fun r m => ?_⟩
  rw [held_eq (inStep_run p world).isSound, h.balance r]
  have some := List.count_pos_iff.mpr m
  have one := List.nodup_iff_count.mp h.openedOnce r
  omega

end Cringle.Tracked
