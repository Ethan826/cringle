import Claims
/-! The proof of C2a. A step that opens something has an owner at once.

Only `answer` ends a step with success. If the step was an open, `answer` adds the
owner in the same step of the machine. Every other rule adds events that neither end a
step with success nor come between the two. -/
namespace Cringle.Tracked

/-- A step ended with success. -/
def Succeeds : Event → Prop
  | .ended _ (.ok _) => True
  | _ => False

/-- The check of C2a at one event. -/
def ownedNext (past : Trace) (e : Event) (future : Trace) : Bool :=
  match e with
  | .ended step (.ok _) =>
    !past.any (fun | .began step' true _ => step' = step | _ => false) ||
      match future with
      | .owned resource _ :: _ => resource = step
      | _ => false
  | _ => true

theorem atEach_iff (p : Trace → Event → Trace → Bool) (t : Trace) :
    atEach p t = true ↔
      ∀ past e future, t = past ++ e :: future → p past e future = true := by
  simp only [atEach, List.all_eq_true, List.mem_range]
  constructor
  · intro h past e future ht
    have := h past.length (by simp [ht])
    simpa [ht] using this
  · intro h i hi
    have : t.drop i = t[i] :: t.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [this]
    exact h _ _ _ (by rw [← this, List.take_append_drop])

theorem ownsAtOnce_iff (t : Trace) :
    ownsAtOnce t = true ↔
      ∀ past e future, t = past ++ e :: future → ownedNext past e future = true :=
  atEach_iff ownedNext t

theorem ownedNext_of_not_succeeds {past future : Trace} {e : Event} (h : ¬ Succeeds e) :
    ownedNext past e future = true := by
  unfold ownedNext
  split
  · exact absurd trivial h
  · rfl

/-- More events after an event cannot take its owner away. -/
theorem ownedNext_append {past future more : Trace} {e : Event}
    (h : ownedNext past e future = true) : ownedNext past e (future ++ more) = true := by
  cases e with
  | ended step reply =>
    cases reply with
    | ok v =>
      cases future with
      | nil => simp_all [ownedNext]
      | cons f rest => cases f <;> simpa [ownedNext] using h
    | _ => rfl
  | _ => rfl

/-- The trace may grow by events that end no step with success. -/
theorem owns_append {t more : Trace} (h : ownsAtOnce t = true)
    (quiet : ∀ e ∈ more, ¬ Succeeds e) : ownsAtOnce (t ++ more) = true := by
  rw [ownsAtOnce_iff] at *
  intro past e future split
  rcases List.append_eq_append_iff.mp split with ⟨rest, hpast, hmore⟩ | ⟨rest, ht, hrest⟩
  · exact ownedNext_of_not_succeeds (quiet e (by simp [hmore]))
  · cases rest with
    | nil =>
      simp only [List.nil_append] at hrest
      exact ownedNext_of_not_succeeds (quiet e (by simp [← hrest]))
    | cons f rest =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      exact ownedNext_append (h past e rest ht)

/-- No open with this number has started. -/
def NotOpened (step : Id) (t : Trace) : Prop := ∀ shielded, Event.began step true shielded ∉ t

/-- A trace grows by two pieces. The first is quiet but for its first event. -/
theorem owns_push {t more : Trace} {e : Event} (h : ownsAtOnce t = true)
    (first : ownedNext t e more = true) (quiet : ∀ e ∈ more, ¬ Succeeds e) :
    ownsAtOnce (t ++ e :: more) = true := by
  rw [ownsAtOnce_iff] at *
  intro past e' future split
  rcases List.append_eq_append_iff.mp split with ⟨rest, hpast, hmore⟩ | ⟨rest, ht, hrest⟩
  · cases rest with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hmore
      obtain ⟨rfl, rfl⟩ := hmore
      simpa [hpast] using first
    | cons f rest =>
      simp only [List.cons_append, List.cons.injEq] at hmore
      exact ownedNext_of_not_succeeds (quiet e' (by simp [hmore.2]))
  · cases rest with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      simpa [ht] using first
    | cons f rest =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      exact ownedNext_append (h past e' rest ht)

/-- A step that is no open may end with success. -/
theorem owns_ended {t : Trace} {step : Id} {v : Val} (h : ownsAtOnce t = true)
    (plain : NotOpened step t) : ownsAtOnce (t ++ [.ended step (.ok v)]) = true := by
  refine owns_push h ?_ (by simp)
  simp only [ownedNext, Bool.or_false, Bool.not_eq_true', List.any_eq_false]
  intro e he
  split
  · rename_i step' shielded
    intro same
    simp only [decide_eq_true_eq] at same
    exact plain shielded (same ▸ he)
  · simp

/-- So may an open, with its owner beside it. -/
theorem owns_owned {t : Trace} {step scope : Id} {v : Val} (h : ownsAtOnce t = true) :
    ownsAtOnce (t ++ [.ended step (.ok v), .owned step scope]) = true := by
  refine owns_push h ?_ (by simp [Succeeds])
  simp [ownedNext]

/-! ## Every rule but `answer` is quiet -/

/-- The host is not working on a step. -/
def Idle (s : State) : Prop := ∀ step opens, s.mode ≠ .wait step opens

/-- From `s` to `s'`, no step ends with success, each new step has a new number, and
nobody starts to wait. -/
structure Quiet (s s' : State) : Prop where
  grows : ∃ more, s'.trace = s.trace ++ more ∧ (∀ e ∈ more, ¬ Succeeds e) ∧
    ∀ step opens shielded, Event.began step opens shielded ∉ more
  fresh : s.fresh ≤ s'.fresh
  idle : Idle s → Idle s'

theorem Quiet.refl (s : State) : Quiet s s := ⟨⟨[], by simp⟩, Nat.le_refl _, id⟩

theorem Quiet.trans {a b c : State} (h : Quiet a b) (h' : Quiet b c) : Quiet a c := by
  obtain ⟨⟨m, hm, q, n⟩, f, i⟩ := h
  obtain ⟨⟨m', hm', q', n'⟩, f', i'⟩ := h'
  refine ⟨⟨m ++ m', by simp [hm, hm'], ?_, ?_⟩, Nat.le_trans f f', i' ∘ i⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact q e h
    · exact q' e h
  · intro step opens shielded he
    rcases List.mem_append.mp he with h | h
    · exact n _ _ _ h
    · exact n' _ _ _ h

/-- An event that ends no step with success and starts none. -/
def isCalm : Event → Bool
  | .ended _ (.ok _) | .began .. => false
  | _ => true

/-- A rule that adds calm events and does not wait is quiet. -/
theorem Quiet.of {s s' : State} (more : Trace) (trace : s'.trace = s.trace ++ more)
    (calm : more.all isCalm = true) (fresh : s.fresh ≤ s'.fresh) (idle : Idle s → Idle s') :
    Quiet s s' := by
  simp only [List.all_eq_true] at calm
  refine ⟨⟨more, trace, ?_, ?_⟩, fresh, idle⟩
  · intro e he hs
    have := calm e he
    unfold Succeeds at hs
    split at hs
    · simp [isCalm] at this
    · exact hs
  · intro step opens shielded he
    simpa [isCalm] using calm _ he

namespace State

theorem quiet_emit (s : State) {es : List Event} (h : es.all isCalm = true) :
    Quiet s (s.emit es) := .of es rfl h (Nat.le_refl _) id

theorem quiet_notice (s : State) (no : Nat) : Quiet s (s.notice no) := by
  unfold notice
  split
  · exact .refl s
  · exact .of [.noticed no] rfl rfl (Nat.le_refl _) id

theorem quiet_notices (es : List (Nat × Err)) (s : State) :
    Quiet s (es.foldl (fun s e => s.notice e.1) s) := by
  induction es generalizing s with
  | nil => exact .refl s
  | cons e es ih => exact (s.quiet_notice e.1).trans (ih _)

theorem quiet_note (s : State) (es : List (Nat × Err)) : Quiet s (s.note es) := by
  have h := quiet_notices es s
  exact ⟨h.grows, h.fresh, h.idle⟩

/-- Rules that only choose what runs next. -/
theorem quiet_mode (s : State) (stack : Stack) {mode : Mode}
    (h : ∀ step opens, mode ≠ .wait step opens) : Quiet s { s with stack, mode } :=
  .of [] (by simp) rfl (Nat.le_refl _) fun _ => h

theorem quiet_leave (s : State) (x : Exit) : Quiet s (s.leave x) :=
  s.quiet_mode s.stack (by simp)

theorem quiet_throw (s : State) (e : Err) (by_ : By) : Quiet s (s.throw e by_) :=
  .of [.raised s.fresh e by_] rfl rfl (Nat.le_succ _) fun _ => by simp [Idle, throw, emit]

theorem quiet_refuse (s : State) (x : Exit) : Quiet s (s.refuse x) := by
  refine Quiet.trans ?_ ((quiet_note _ _).trans (quiet_leave _ x))
  exact .of [.raised s.fresh .refused .library] rfl rfl (Nat.le_succ _) id

theorem quiet_endEarly (s : State) (x : Exit) : Quiet s (s.endEarly x) := by
  refine Quiet.trans ?_ ((quiet_note _ _).trans (quiet_leave _ x))
  exact .of [.raised s.fresh .endedEarly .library] rfl rfl (Nat.le_succ _) id

theorem quiet_look (s : State) (o : Out) : Quiet s (s.look o) := by
  unfold look
  split
  · exact (s.quiet_emit rfl).trans (quiet_leave _ _)
  · exact (s.quiet_emit rfl).trans (quiet_leave _ _)
  · exact s.quiet_mode s.stack (by simp)

theorem quiet_push (s : State) (f : Frame) (p : Prog) : Quiet s (s.push f p) :=
  s.quiet_mode _ (by simp)

theorem quiet_enter (s : State) (kind : Kind) (frame : Id → Frame) (p : Prog) :
    Quiet s (s.enter kind frame p) := by
  refine Quiet.trans ?_ (quiet_push _ _ _)
  exact .of [.enter s.fresh kind] rfl rfl (Nat.le_succ _) id

theorem quiet_stop (s : State) (reason : Stop) : Quiet s (s.stop reason) := by
  unfold stop
  dsimp only
  split
  · exact s.quiet_refuse _
  · exact (s.quiet_emit rfl).trans (quiet_leave _ _)
  · exact (s.quiet_emit rfl).trans (quiet_leave _ _)
  · exact s.quiet_throw _ _

theorem unanswered_free {s : State} (free : isFree s.stack = true) :
    s.unanswered = s.start (some .unhandled) none .unanswered := ite_eq_left free

theorem unanswered_inside {s : State} (inside : isFree s.stack = false) :
    s.unanswered = s.throw .unhandled .library := ite_eq_right (by simp [inside])

/-- A request without an answer starts no step. -/
theorem quiet_unanswered (s : State) : Quiet s s.unanswered := by
  cases free : isFree s.stack with
  | false => rw [unanswered_inside free]; exact s.quiet_throw _ _
  | true =>
    rw [unanswered_free free]
    unfold start
    split
    · exact s.quiet_refuse _
    · exact s.quiet_look _
    · exact (s.quiet_throw _ _).trans (quiet_leave _ _)
    · simp_all

theorem quiet_ask (s : State) (key : Nat) (v : Val) : Quiet s (s.ask key v) := by
  unfold ask
  dsimp only
  split
  · exact s.quiet_refuse _
  · exact (s.quiet_emit rfl).trans (quiet_push _ _ _)
  · exact s.quiet_unanswered

theorem quiet_finalize (s : State) (cleanup : Prog) (scope : Id) :
    Quiet s (s.finalize cleanup scope) :=
  .of [.owned s.fresh scope] rfl rfl (Nat.le_succ _) fun _ => by simp [Idle, finalize, emit]

theorem quiet_endBlock (s : State) (out : Out) : Quiet s (s.endBlock out) := by
  unfold endBlock
  split
  · exact s.quiet_endEarly _
  · exact (s.quiet_note _).trans (quiet_endEarly _ _)
  · exact s.quiet_look _

theorem quiet_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    Quiet s (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (s.quiet_note _).trans (quiet_look _ _)
    · exact (s.quiet_throw _ _).trans (quiet_endBlock _ _)
  · exact s.quiet_endBlock _

theorem quiet_tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) : Quiet s (s.tidy id kind owed out errors) := by
  unfold tidy
  split
  · exact (s.quiet_emit rfl).trans (quiet_finish _ _ _)
  · rename_i job rest
    refine (s.quiet_emit ?_).trans (quiet_push _ _ _)
    cases job.resource <;> rfl

theorem quiet_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    Quiet s (s.endFinally id out tail result) := by
  unfold endFinally
  dsimp only
  split <;> exact .of [_] rfl rfl (Nat.le_refl _) fun _ => by simp [Idle, go, emit]

theorem quiet_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) : Quiet s (s.recovered id reason pick next) := by
  unfold recovered
  dsimp only
  refine (s.quiet_emit (es := [.closed id]) rfl).trans ?_
  split
  · exact (quiet_throw _ _ _).trans (quiet_endBlock _ _)
  · exact quiet_endEarly _ _
  · exact quiet_look _ _
  · exact quiet_enter _ _ _ _

theorem quiet_settle (s : State) (o : Out) : Quiet s (s.settle o) :=
  .of [.settled _ s.errors] rfl rfl (Nat.le_refl _) fun _ => by simp [Idle, settle, emit]

theorem quiet_hear (s : State) (cancel : Option Err) : Quiet s (s.hear cancel) := by
  unfold hear
  split
  · exact .of [.cancel _] rfl rfl (Nat.le_refl _) id
  · exact .refl s

theorem quiet_pass (s : State) (o : Out) (f : Frame) : Quiet s (s.pass o f) := by
  have on : Quiet s { s with mode := .out o } := s.quiet_mode s.stack (by simp)
  unfold pass
  dsimp only
  split
  · exact s.quiet_mode _ (by simp)
  · exact (s.quiet_emit rfl).trans (quiet_mode _ _ (by simp))
  · split
    · exact s.quiet_recovered _ _ _ _
    · exact on.trans (quiet_emit _ rfl)
  · exact on.trans (quiet_emit _ rfl)
  · exact on.trans (quiet_emit _ rfl)
  · exact on.trans (quiet_emit _ rfl)
  · exact on.trans (quiet_emit _ rfl)
  · exact (s.quiet_emit rfl).trans (quiet_look _ _)
  · exact (s.quiet_emit rfl).trans (quiet_look _ _)
  · exact on.trans (quiet_emit _ rfl)
  · exact (s.quiet_emit rfl).trans (quiet_push _ _ _)
  · exact s.quiet_endFinally _ _ _ _
  · exact s.quiet_leave _
  · exact (s.quiet_note _).trans (quiet_leave _ _)
  · exact s.quiet_leave _
  · refine Quiet.trans ?_ ((quiet_emit _ rfl).trans (quiet_tidy _ _ _ _ _ _))
    split
    · exact s.quiet_notice _
    · exact .refl s
  · exact (s.quiet_notice _).trans (quiet_tidy _ _ _ _ _ _)
  · exact (s.quiet_note _).trans (quiet_tidy _ _ _ _ _ _)
  · exact s.quiet_tidy _ _ _ _ _
  · exact on

end State

/-! ## The invariant -/

/-- C2a holds so far, and the number of each step that started is used up. -/
structure Sound (s : State) : Prop where
  owns : ownsAtOnce s.trace = true
  used : ∀ step opens shielded, Event.began step opens shielded ∈ s.trace → step < s.fresh

/-- Also, if the host works on a step that opens nothing, no open has its number. -/
structure Good (s : State) : Prop extends Sound s where
  plain : ∀ step, s.mode = .wait step none → NotOpened step s.trace

theorem Sound.quiet {s s' : State} (h : Sound s) (q : Quiet s s') : Sound s' := by
  obtain ⟨⟨more, trace, calm, unstarted⟩, fresh, _⟩ := q
  refine ⟨trace ▸ owns_append h.owns calm, ?_⟩
  intro step opens shielded he
  rw [trace] at he
  rcases List.mem_append.mp he with he | he
  · exact Nat.lt_of_lt_of_le (h.used _ _ _ he) fresh
  · exact absurd he (unstarted _ _ _)

theorem Sound.good {s : State} (h : Sound s) (idle : Idle s) : Good s :=
  ⟨h, fun step wait => absurd wait (idle step none)⟩

/-- A quiet rule keeps the invariant while nobody waits. -/
theorem Good.quiet {s s' : State} (h : Good s) (idle : Idle s) (q : Quiet s s') : Good s' :=
  (h.toSound.quiet q).good (q.idle idle)

namespace State

theorem idle_look (s : State) (o : Out) : Idle (s.look o) := by
  unfold look
  split <;> simp [Idle, leave, emit]

theorem idle_throw (s : State) (e : Err) (by_ : By) : Idle (s.throw e by_) := by
  simp [Idle, throw, emit]

theorem hear_mode (s : State) (cancel : Option Err) : (s.hear cancel).mode = s.mode := by
  unfold hear
  split <;> rfl

theorem good_hear {s : State} (h : Good s) (cancel : Option Err) : Good (s.hear cancel) := by
  have q := s.quiet_hear cancel
  refine ⟨h.toSound.quiet q, ?_⟩
  intro step wait shielded he
  rw [hear_mode] at wait
  obtain ⟨more, trace, _, unstarted⟩ := q.grows
  rw [trace] at he
  rcases List.mem_append.mp he with he | he
  · exact h.plain step wait shielded he
  · exact unstarted _ _ _ he

/-- Starting a step uses a new number. -/
theorem good_start {s : State} (h : Good s) (idle : Idle s) (breaks : Option Err)
    (opens : Option (Id × (Val → Prog))) : Good (s.start breaks opens) := by
  unfold start
  split
  · exact h.quiet idle (s.quiet_refuse _)
  · exact h.quiet idle (s.quiet_look _)
  · exact h.quiet idle ((s.quiet_throw _ _).trans (quiet_leave _ _))
  · refine ⟨⟨owns_append h.owns (by simp [Succeeds]), ?_⟩, ?_⟩
    · intro step opens' shielded he
      simp only [emit, List.mem_append, List.mem_singleton, Event.began.injEq] at he
      rcases he with he | ⟨rfl, _⟩
      · exact Nat.lt_succ_of_lt (h.used _ _ _ he)
      · exact Nat.lt_succ_self _
    · intro step wait shielded he
      simp only [emit, Mode.wait.injEq] at wait
      obtain ⟨rfl, rfl⟩ := wait
      simp only [emit, List.mem_append, List.mem_singleton, Event.began.injEq] at he
      rcases he with he | ⟨_, impossible, _⟩
      · exact Nat.lt_irrefl _ (h.used _ _ _ he)
      · simp at impossible

/-- The only rule that ends a step with success. An open gets its owner here. -/
theorem good_answer {s : State} {step : Id} {opens : Option (Id × (Val → Prog))}
    (h : Good s) (wait : s.mode = .wait step opens) (reply : Reply) :
    Good (s.answer step opens reply) := by
  cases reply with
  | pending => exact h
  | ok v =>
    cases opens with
    | none =>
      have sound : Sound (s.emit [.ended step (.ok v)]) :=
        ⟨owns_ended h.owns (h.plain step wait), fun _ _ _ he => h.used _ _ _ (by
          simpa [emit] using he)⟩
      exact (sound.quiet (quiet_look _ _)).good (idle_look _ _)
    | some pair =>
      obtain ⟨scope, release⟩ := pair
      have sound : Sound (({ s.emit [.ended step (.ok v)] with
          stack := own scope ⟨step, release v⟩ s.stack }).emit [.owned step scope]) := by
        refine ⟨?_, fun _ _ _ he => h.used _ _ _ (by simpa [emit] using he)⟩
        simpa [emit] using owns_owned (scope := scope) h.owns
      exact (sound.quiet (quiet_look _ _)).good (idle_look _ _)
  | fail e =>
    have sound : Sound (s.emit [.ended step (.fail e)]) := h.toSound.quiet (s.quiet_emit rfl)
    unfold answer
    dsimp only
    split
    · split
      · exact (sound.quiet (quiet_look _ _)).good (idle_look _ _)
      · exact (sound.quiet ((quiet_throw _ _ _).trans (quiet_look _ _))).good (idle_look _ _)
    · exact (sound.quiet (quiet_throw _ _ _)).good (idle_throw _ _ _)

theorem good_reserve {s : State} (h : Good s) (idle : Idle s) {next : Id → State}
    (hn : ∀ id, Good (next id)) : Good (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact h.quiet idle (s.quiet_refuse _)
  · exact hn _
  · exact h.quiet idle s.quiet_unanswered

theorem good_begin {s : State} (h : Good s) (idle : Idle s) (breaks : Option Err) (p : Prog) :
    Good (s.begin breaks p) := by
  cases p with
  | host => exact good_start h idle breaks none
  | acquire release => exact good_reserve h idle fun _ => good_start h idle breaks _
  | finalizer cleanup => exact good_reserve h idle fun _ => h.quiet idle (s.quiet_finalize _ _)
  | ret v => exact h.quiet idle (s.quiet_mode s.stack (by simp))
  | code label =>
    exact h.quiet idle ((s.quiet_mode s.stack (mode := .out (.value 0)) (by simp)).trans
      (quiet_emit _ rfl))
  | raise e => exact h.quiet idle (s.quiet_throw _ _)
  | stop reason => exact h.quiet idle (s.quiet_stop _)
  | ask key v => exact h.quiet idle (s.quiet_ask _ _)
  | bind | tryCatch | «forever» => exact h.quiet idle (s.quiet_push _ _)
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    simp only [begin]
    exact h.quiet idle (s.quiet_enter _ _ _)

end State

/-- One step of the machine keeps the invariant. -/
theorem good_step {s : State} (h : Good s) (i : Input) : Good (step i s) := by
  have heard := State.good_hear h i.cancel
  have mode := s.hear_mode i.cancel
  unfold step
  split
  · exact h
  · rename_i p hm
    have idle : Idle s := by simp [Idle, hm]
    have idle' : Idle (s.hear i.cancel) := by simp [Idle, mode, hm]
    split
    · exact heard.quiet idle' (State.quiet_look _ _)
    · exact h.quiet idle ((s.quiet_mode s.stack (mode := .run p) (by simp)).trans
        (State.quiet_emit _ rfl))
  · rename_i p hm
    exact State.good_begin heard (by simp [Idle, mode, hm]) _ _
  · rename_i id opens hm
    exact State.good_answer heard (by rw [mode, hm]) _
  · rename_i o hm
    have idle : Idle (s.hear i.cancel) := by simp [Idle, mode, hm]
    dsimp only
    split
    · exact heard.quiet idle (State.quiet_settle _ _)
    · rename_i f k _
      exact heard.quiet idle (((s.hear i.cancel).quiet_mode k (mode := (s.hear i.cancel).mode)
        idle).trans (State.quiet_pass _ _ _))

theorem good_run (p : Prog) (world : List Input) : Good (run p world) := by
  have from_ : ∀ s, Good s → Good (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun s h => h
    | cons i rest ih => exact fun s h => ih _ (good_step h i)
  exact from_ _ ⟨⟨by simp [start, ownsAtOnce, atEach], by simp [start]⟩, by simp [start]⟩

/-- C2a. A step that opens something has an owner at once, in every run. -/
theorem ownsAtOnce_always : C2a := fun p world => (good_run p world).owns

end Cringle.Tracked
