import OwnsAtOnce
/-! In every run, no two steps, blocks or errors have the same number, and no resource gets two
owners.

A step that starts, a block that opens and an error that is thrown each take the next number of
the machine. So does a cleanup from `addFinalizer`. `Takes` says that a rule of the machine gives
only numbers that nothing had before. It holds for every rule but one: when an open succeeds, its
resource gets the number of its step. For that rule, the invariant also says that the number of an
open that still waits belongs to no resource. This file needs nothing about the reader. -/
namespace Cringle.Tracked

/-- The number that a step, a block or an error gets with this event. -/
def Event.number : Event → Option Id
  | .began n .. | .enter n _ | .raised n .. => some n
  | _ => none

/-- The numbers of all steps, blocks and errors of a trace, in order. -/
def numbered (t : Trace) : List Id := t.filterMap Event.number

theorem numbered_append (t more : Trace) :
    numbered (t ++ more) = numbered t ++ numbered more := List.filterMap_append

theorem opened_append (t more : Trace) :
    opened (t ++ more) = opened t ++ opened more := List.filterMap_append

/-! ## What the claim says about the numbers -/

/-- A check that does not look ahead holds after one more event if it held before and the new
event passes. -/
theorem atEach_snoc (p : Trace → Event → Bool) (t : Trace) (e : Event) :
    atEach (fun past e _ => p past e) (t ++ [e]) =
      (atEach (fun past e _ => p past e) t && p t e) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, atEach_iff, atEach_iff]
  constructor
  · intro h
    refine ⟨fun past e' future split => h past e' (future ++ [e]) (by simp [split]), h t e [] rfl⟩
  · rintro ⟨before, last⟩ past e' future split
    rcases List.eq_nil_or_concat future with rfl | ⟨future, e'', rfl⟩
    · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
      obtain rfl := List.singleton_inj.mp same
      exact last
    · refine before past e' future ?_
      have : t ++ [e] = (past ++ e' :: future) ++ [e''] := by simpa using split
      exact (List.append_inj' this rfl).1

/-- The second half of C1c says that two lists have no number twice. -/
theorem numbersOnce_iff (t : Trace) :
    numbersOnce t = true ↔ (numbered t).Nodup ∧ (opened t).Nodup := by
  suffices ∀ reversed : Trace, numbersOnce reversed.reverse = true ↔
      (numbered reversed.reverse).Nodup ∧ (opened reversed.reverse).Nodup by
    simpa using this t.reverse
  intro reversed
  induction reversed with
  | nil => simp [numbersOnce, atEach, numbered, opened]
  | cons e before ih =>
    rw [List.reverse_cons, numbered_append, opened_append, List.nodup_append, List.nodup_append]
    generalize before.reverse = t at ih ⊢
    unfold numbersOnce at ih ⊢
    rw [atEach_snoc, Bool.and_eq_true, ih]
    have isNew (n : Id) : (t.any fun
        | .began n' .. | .enter n' _ | .raised n' .. => decide (n = n')
        | _ => false) = false ↔ n ∉ numbered t := by
      rw [List.any_eq_false, numbered, List.mem_filterMap]
      constructor
      · rintro h ⟨e, mem, same⟩
        have := h e mem
        cases e <;> simp_all [Event.number]
      · intro h e mem
        have := fun same => h ⟨e, mem, same⟩
        cases e <;> simp [Event.number] at this ⊢ <;> exact fun same => this same.symm
    cases e <;>
      simp [numbered, opened, Event.number] at isNew ⊢ <;> grind

/-! ## New numbers -/

/-- These numbers are different, and the machine gave them between these two moments. -/
def New (first next : Nat) (numbers : List Nat) : Prop :=
  numbers.Nodup ∧ ∀ n ∈ numbers, first ≤ n ∧ n < next

theorem New.append {a b c : Nat} {l more : List Nat} (h : New a b l) (h' : New b c more)
    (ab : a ≤ b) (bc : b ≤ c) : New a c (l ++ more) := by
  refine ⟨List.nodup_append.mpr ⟨h.1, h'.1, fun n m n' m' => ?_⟩, fun n m => ?_⟩
  · have := h.2 n m
    have := h'.2 n' m'
    omega
  · rcases List.mem_append.mp m with m | m
    · have := h.2 n m
      omega
    · have := h'.2 n m
      omega

theorem New.none (a b : Nat) : New a b [] := ⟨List.nodup_nil, by simp⟩

theorem New.one (a : Nat) : New a (a + 1) [a] := ⟨by simp, by simp⟩

/-- From `s` to `s'`, each step, block, error and resource gets a number that nothing had. -/
structure Takes (s s' : State) : Prop where
  grows : ∃ more, s'.trace = s.trace ++ more ∧
    New s.fresh s'.fresh (numbered more) ∧ New s.fresh s'.fresh (opened more)
  fresh : s.fresh ≤ s'.fresh

theorem Takes.trans {a b c : State} (h : Takes a b) (h' : Takes b c) : Takes a c := by
  obtain ⟨⟨more, trace, numbers, owned⟩, fresh⟩ := h
  obtain ⟨⟨more', trace', numbers', owned'⟩, fresh'⟩ := h'
  refine ⟨⟨more ++ more', by rw [trace', trace, List.append_assoc], ?_, ?_⟩,
    Nat.le_trans fresh fresh'⟩
  · rw [numbered_append]; exact numbers.append numbers' fresh fresh'
  · rw [opened_append]; exact owned.append owned' fresh fresh'

/-- A rule that gives no number. -/
theorem Takes.none {s s' : State} (more : Trace) (trace : s'.trace = s.trace ++ more)
    (fresh : s'.fresh = s.fresh) (numbers : numbered more = []) (owned : opened more = []) :
    Takes s s' :=
  ⟨⟨more, trace, by rw [numbers]; exact .none _ _, by rw [owned]; exact .none _ _⟩,
    Nat.le_of_eq fresh.symm⟩

/-- A rule that records nothing. -/
theorem Takes.same {s s' : State} (trace : s'.trace = s.trace := by rfl)
    (fresh : s'.fresh = s.fresh := by rfl) : Takes s s' :=
  .none [] (by simp [trace]) fresh rfl rfl

/-- A step, a block or an error takes the next number. -/
theorem Takes.next {s s' : State} (e : Event) (number : e.number = some s.fresh)
    (trace : s'.trace = s.trace ++ [e] := by rfl)
    (fresh : s'.fresh = s.fresh + 1 := by rfl) : Takes s s' := by
  refine ⟨⟨[e], trace, ?_, ?_⟩, by omega⟩
  · rw [fresh]; simpa [numbered, number] using New.one s.fresh
  · cases e <;> simp [Event.number] at number <;> exact .none _ _

namespace State

/-! ## Every rule but the end of an open takes new numbers -/

theorem takes_notice (s : State) (no : Nat) : Takes s (s.notice no) := by
  unfold notice
  split
  · exact .same
  · exact .none [.noticed no] rfl rfl rfl rfl

theorem takes_note (s : State) (es : List (Nat × Err)) : Takes s (s.note es) := by
  suffices ∀ s : State, Takes s (es.foldl (fun s e => s.notice e.1) s) from
    (this s).trans .same
  induction es with
  | nil => exact fun _ => .same
  | cons e es ih => exact fun s => (takes_notice s e.1).trans (ih _)

theorem takes_throw (s : State) (e : Err) (by_ : By) : Takes s (s.throw e by_) :=
  .next (.raised s.fresh e by_) rfl

theorem takes_report (s : State) (x : Exit) (e : Err) :
    Takes s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) :=
  (Takes.next (s' := { s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library])
    (.raised s.fresh e .library) rfl).trans ((takes_note _ [(s.fresh, e)]).trans .same)

theorem takes_look (s : State) (o : Out) : Takes s (s.look o) := by
  unfold look
  split
  · exact .none [.seen] rfl rfl rfl rfl
  · exact .none [.seen] rfl rfl rfl rfl
  · exact .same

theorem takes_endBlock (s : State) (out : Out) : Takes s (s.endBlock out) := by
  unfold endBlock
  split
  · exact takes_report s _ _
  · exact (takes_note s _).trans (takes_report _ _ _)
  · exact takes_look s _

theorem takes_finish (s : State) (out : Out) (errors : List (Nat × Err)) :
    Takes s (s.finish out errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact (takes_note s _).trans (takes_look _ _)
    · exact (takes_throw s _ _).trans (takes_endBlock _ _)
  · exact takes_endBlock s _

theorem takes_tidy (s : State) (id : Id) (kind : Kind) (owed : List Job) (out : Out)
    (errors : List (Nat × Err)) : Takes s (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil =>
    exact (Takes.none (s' := s.emit [.left id kind .finished]) [.left id kind .finished]
      rfl rfl rfl rfl).trans (takes_finish _ _ _)
  | cons job rest =>
    refine .none (job.resource.toList.map (.release · id)) rfl rfl ?_ ?_ <;>
      cases job.resource <;> rfl

theorem takes_endFinally (s : State) (id : Id) (out : Out) (tail : Tail) (result : Out) :
    Takes s (s.endFinally id out tail result) := by
  unfold endFinally
  cases result <;> cases tail <;> exact .none [.left id .plain _] rfl rfl rfl rfl

theorem takes_recovered (s : State) (id : Id) (reason : Stop) (pick : Pick)
    (next : Stop → Prog) : Takes s (s.recovered id reason pick next) := by
  refine Takes.trans (b := s.emit [.closed id]) (.none [.closed id] rfl rfl rfl rfl) ?_
  unfold recovered
  dsimp only
  split
  · exact (takes_throw _ _ _).trans (takes_endBlock _ _)
  · exact takes_report _ _ _
  · exact takes_look _ _
  · exact .next (.enter _ .replacement) rfl

theorem takes_pass (s : State) (o : Out) (f : Frame) : Takes s (s.pass o f) := by
  cases f with
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Takes s (if to = some id then _ else _)
        split
        · exact takes_recovered s id reason _ next
        · exact .none [.left id .recovery .finished] rfl rfl rfl rfl
      | _ => exact .none [.left id .recovery .finished] rfl rfl rfl rfl
    | _ => exact .none [.left id .recovery .finished] rfl rfl rfl rfl
  | clause id =>
    have answered (why : Why) : Takes s (s.emit [.answered id why]) :=
      .none [.answered id why] rfl rfl rfl rfl
    cases o with
    | leave x => exact .none [.answered id _] rfl rfl rfl rfl
    | _ => exact (answered _).trans (takes_look _ _)
  | tryFinally id cleanup tail => exact .none [.clean id .plain _] rfl rfl rfl rfl
  | inFinally id out tail => exact takes_endFinally s id out tail o
  | closer x => cases o <;> first | exact .same | exact (takes_note s _).trans .same
  | guard id kind owed =>
    have cleans (s : State) : Takes s (s.emit [.clean id kind (why o)]) :=
      .none [.clean id kind (why o)] rfl rfl rfl rfl
    cases o with
    | thrown no e => exact (takes_notice s no).trans ((cleans _).trans (takes_tidy _ _ _ _ _ _))
    | _ => exact (cleans s).trans (takes_tidy _ _ _ _ _ _)
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact (takes_notice s no).trans (takes_tidy _ _ _ _ _ _)
      | _ => exact (takes_note s _).trans (takes_tidy _ _ _ _ _ _)
    | _ => cases out <;> exact takes_tidy _ _ _ _ _ _
  | tryCatch next =>
    cases o with
    | thrown no e => exact .none [.caught no] rfl rfl rfl rfl
    | _ => exact .same
  | handle id => exact .none [.left id .handler .finished] rfl rfl rfl rfl
  | replacement id => exact .none [.left id .replacement .finished] rfl rfl rfl rfl
  | callee id => exact .none [.left id .generator .finished] rfl rfl rfl rfl
  | _ => cases o <;> exact .same

theorem takes_start (s : State) (breaks : Option Err) (opens : Option (Id × (Val → Prog)))
    {by_ : By} : Takes s (s.start breaks opens by_) := by
  unfold start
  split
  · exact takes_report s _ _
  · exact takes_look s _
  · exact (takes_throw s _ _).trans .same
  · exact .next (.began ..) rfl

theorem takes_unanswered (s : State) : Takes s s.unanswered := by
  unfold unanswered
  split
  · exact takes_start s _ none
  · exact takes_throw s _ _

theorem takes_reserve (s : State) {next : Id → State} (goes : ∀ id, Takes s (next id)) :
    Takes s (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact takes_report s _ _
  · exact goes _
  · exact takes_unanswered s

/-- `addFinalizer` takes a number for its cleanup, and `opened` lists it, but `numbered` does not.
-/
theorem takes_finalize (s : State) (cleanup : Prog) (scope : Id) :
    Takes s (s.finalize cleanup scope) :=
  ⟨⟨[.owned s.fresh scope], rfl, .none _ _, .one s.fresh⟩, Nat.le_succ _⟩

theorem takes_begin (s : State) (breaks : Option Err) (p : Prog) :
    Takes s (s.begin breaks p) := by
  cases p with
  | host => exact takes_start s breaks none
  | acquire release => exact takes_reserve s fun _ => takes_start s breaks _
  | finalizer cleanup => exact takes_reserve s (takes_finalize s cleanup)
  | stop reason =>
    show Takes s (s.stop reason)
    unfold stop
    dsimp only
    split
    · exact takes_report s _ _
    · exact .none [.stopped reason _] rfl rfl rfl rfl
    · exact .none [.stopped reason none] rfl rfl rfl rfl
    · exact takes_throw s _ _
  | ask key v =>
    show Takes s (s.ask key v)
    unfold ask
    dsimp only
    split
    · exact takes_report s _ _
    · exact .none [.asked _] rfl rfl rfl rfl
    · exact takes_unanswered s
  | raise e => exact takes_throw s _ _
  | code label => exact .none [.code label] rfl rfl rfl rfl
  | call | handle | recover | tryFinally | ensuring | «scoped» =>
    exact .next (.enter s.fresh _) rfl
  | _ => exact .same

/-- The host answers a step that opens nothing, or the open failed. -/
theorem takes_answer (s : State) (step : Id) (opens : Option (Id × (Val → Prog)))
    (reply : Reply) (plain : ∀ v, reply = .ok v → opens = none) :
    Takes s (s.answer step opens reply) := by
  have ended : Takes s (s.emit [.ended step reply]) := .none [.ended step reply] rfl rfl rfl rfl
  cases reply with
  | pending => exact .same
  | ok v =>
    obtain rfl := plain v rfl
    exact ended.trans (takes_look _ _)
  | fail e =>
    refine ended.trans ?_
    unfold answer
    dsimp only
    split
    · split
      · exact takes_look _ _
      · exact (takes_throw _ _ _).trans (takes_look _ _)
    · exact takes_throw _ _ _

theorem takes_hear (s : State) (cancel : Option Err) : Takes s (s.hear cancel) := by
  unfold hear
  split
  · exact .none [.cancel _] rfl rfl rfl rfl
  · exact .same

theorem takes_settle (s : State) (o : Out) : Takes s (s.settle o) :=
  .none [.settled _ _] rfl rfl rfl rfl

/-- An open that starts to wait has the next number, and it has no owner yet. -/
theorem waits_begin {s : State} (idle : Idle s) (breaks : Option Err) (p : Prog) {step : Id}
    {opens : Option (Id × (Val → Prog))} (wait : (s.begin breaks p).mode = .wait step opens) :
    step = s.fresh ∧ (s.begin breaks p).fresh = s.fresh + 1 ∧
      opened (s.begin breaks p).trace = opened s.trace := by
  have start_ (opens' : Option (Id × (Val → Prog)))
      (wait : (s.start breaks opens').mode = .wait step opens) :
      step = s.fresh ∧ (s.start breaks opens').fresh = s.fresh + 1 ∧
        opened (s.start breaks opens').trace = opened s.trace := by
    revert wait
    unfold start
    split
    · exact fun wait => absurd wait ((s.quiet_refuse _).idle idle _ _)
    · exact fun wait => absurd wait (idle_look _ _ _ _)
    · exact fun wait => by simp [leave] at wait
    · intro wait
      exact ⟨(Mode.wait.inj wait).1.symm, rfl, by simp [emit, opened]⟩
  cases p with
  | host => exact start_ _ wait
  | acquire release =>
    revert wait
    show (s.reserve _).mode = _ → _ ∧ (s.reserve _).fresh = _ ∧ opened (s.reserve _).trace = _
    unfold reserve
    dsimp only
    split
    · exact fun wait => absurd wait ((s.quiet_refuse _).idle idle _ _)
    · exact start_ _
    · exact fun wait => absurd wait (s.quiet_unanswered.idle idle _ _)
  | finalizer cleanup =>
    refine absurd wait ?_
    show (s.reserve _).mode ≠ _
    unfold reserve
    dsimp only
    split
    · exact (s.quiet_refuse _).idle idle _ _
    · simp [finalize, emit]
    · exact s.quiet_unanswered.idle idle _ _
  | stop reason => exact absurd wait ((s.quiet_stop _).idle idle _ _)
  | ask key v => exact absurd wait ((s.quiet_ask _ _).idle idle _ _)
  | raise e => exact absurd wait (idle_throw _ _ _ _ _)
  | _ => simp [begin, push, go, enter, emit] at wait

end State

/-! ## Every run -/

/-- The invariant. No step, block or error shares its number with another of these, and no
resource has two owners. The machine has given all these numbers, so the next one is new. An open
that still waits has no owner yet. -/
structure Counts (s : State) : Prop where
  once : (numbered s.trace).Nodup
  used : ∀ n ∈ numbered s.trace, n < s.fresh
  ownedOnce : (opened s.trace).Nodup
  ownedUsed : ∀ r ∈ opened s.trace, r < s.fresh
  waits : ∀ step opens, s.mode = .wait step opens → step < s.fresh ∧ step ∉ opened s.trace

/-- A rule that takes new numbers keeps the invariant. -/
theorem Counts.takes {s s' : State} (h : Counts s) (takes : Takes s s')
    (waits : ∀ step opens, s'.mode = .wait step opens →
      step < s'.fresh ∧ step ∉ opened s'.trace) : Counts s' := by
  obtain ⟨⟨more, trace, numbers, owned⟩, _⟩ := takes
  have old : New 0 s.fresh (numbered s.trace) := ⟨h.once, fun n m => ⟨Nat.zero_le _, h.used n m⟩⟩
  have oldOwned : New 0 s.fresh (opened s.trace) :=
    ⟨h.ownedOnce, fun n m => ⟨Nat.zero_le _, h.ownedUsed n m⟩⟩
  have all := old.append numbers (Nat.zero_le _) (by assumption)
  have allOwned := oldOwned.append owned (Nat.zero_le _) (by assumption)
  rw [← numbered_append, ← trace] at all
  rw [← opened_append, ← trace] at allOwned
  exact ⟨all.1, fun n m => (all.2 n m).2, allOwned.1, fun n m => (allOwned.2 n m).2, waits⟩

/-- An open succeeds, and a scope owns it under the number of its step. -/
theorem Counts.owned {s : State} (h : Counts s) {step scope : Id} (stack : Stack) (v : Val)
    (used : step < s.fresh) (unowned : step ∉ opened s.trace) (out : Out) :
    Counts { (s.emit [.ended step (.ok v)]).emit [.owned step scope] with
      stack, mode := .out out } := by
  have owns : opened (s.trace ++ [.ended step (.ok v)] ++ [.owned step scope]) =
      opened s.trace ++ [step] := by simp [opened]
  have numbers : numbered (s.trace ++ [.ended step (.ok v)] ++ [.owned step scope]) =
      numbered s.trace := by simp [numbered, Event.number]
  refine ⟨?_, ?_, ?_, ?_, by simp⟩ <;> simp only [State.emit]
  · rw [numbers]; exact h.once
  · rw [numbers]; exact h.used
  · rw [owns, List.nodup_append]
    exact ⟨h.ownedOnce, by simp, fun r m r' m' => by
      obtain rfl := List.mem_singleton.mp m'
      exact fun same => unowned (same ▸ m)⟩
  · rw [owns]
    intro r m
    rcases List.mem_append.mp m with m | m
    · exact h.ownedUsed r m
    · obtain rfl := List.mem_singleton.mp m
      exact used

theorem Counts.idle {s s' : State} (h : Counts s) (takes : Takes s s') (idle : Idle s') :
    Counts s' := h.takes takes fun _ _ wait => absurd wait (idle _ _)

theorem counts_hear {s : State} (h : Counts s) (cancel : Option Err) :
    Counts (s.hear cancel) := by
  refine h.takes (s.takes_hear cancel) ?_
  unfold State.hear
  split
  · simpa [State.emit, opened] using h.waits
  · exact h.waits

theorem counts_step {s : State} (h : Counts s) (i : Input) : Counts (step i s) := by
  have heard := counts_hear h i.cancel
  have mode : (s.hear i.cancel).mode = s.mode := by unfold State.hear; split <;> rfl
  unfold step
  split
  · exact h
  · split
    · exact heard.idle (State.takes_look _ _) (State.idle_look _ _)
    · exact h.idle (.none [.start] rfl rfl rfl rfl) fun _ _ => by simp [State.emit]
  · rename_i p run
    refine heard.takes (State.takes_begin _ _ _) fun step opens wait => ?_
    obtain ⟨rfl, fresh, same⟩ :=
      State.waits_begin (fun _ _ => by simp [mode, run]) i.breaks p wait
    rw [fresh, same]
    exact ⟨Nat.lt_succ_self _, fun m => Nat.lt_irrefl _ (heard.ownedUsed _ m)⟩
  · rename_i id opens wait
    have ⟨used, unowned⟩ := heard.waits id opens (mode.trans wait)
    generalize i.reply = reply
    match reply, opens with
    | .pending, _ => exact heard
    | .ok v, some (scope, release) =>
      exact (heard.owned (State.own scope ⟨id, release v⟩ (s.hear i.cancel).stack) v used unowned
        (.value v)).idle (Takes.trans .same (State.takes_look _ _)) (State.idle_look _ _)
    | .ok v, none =>
      exact heard.idle (State.takes_answer _ _ _ _ fun _ _ => rfl) (State.idle_look _ _)
    | .fail e, opens =>
      refine heard.idle (State.takes_answer _ _ _ _ (by simp)) ?_
      unfold State.answer
      dsimp only
      split
      · split <;> exact State.idle_look _ _
      · exact State.idle_throw _ _ _
  · rename_i o out
    have idle : Idle (s.hear i.cancel) := fun _ _ => by simp [mode, out]
    dsimp only
    split
    · exact heard.idle (State.takes_settle _ _) ((State.quiet_settle _ _).idle idle)
    · exact heard.idle
        (Takes.trans .same (State.takes_pass { s.hear i.cancel with stack := _ } _ _))
        ((State.quiet_pass _ _ _).idle fun _ _ => by simp [mode, out])

theorem counts_run (p : Prog) (world : List Input) : Counts (run p world) := by
  have from_ : ∀ s, Counts s → Counts (world.foldl (fun s i => step i s) s) := by
    induction world with
    | nil => exact fun _ h => h
    | cons i rest ih => exact fun _ h => ih _ (counts_step h i)
  exact from_ _ ⟨by simp [start, numbered], by simp [start, numbered], by simp [start, opened],
    by simp [start, opened], by simp [start]⟩

/-- The second half of C1c. In every run, no step, block or error gets a number that an earlier
one had, and no resource gets a second owner. -/
theorem numbersOnce_always : Always numbersOnce := fun p world =>
  have counts := counts_run p world
  (numbersOnce_iff _).mpr ⟨counts.once, counts.ownedOnce⟩

end Cringle.Tracked
