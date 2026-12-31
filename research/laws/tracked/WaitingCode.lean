import RuleEvents
import StopsReported
/-! Which code an announced program can still run.

`Prog.hasOnly ok` says that each line of a program has a label that `ok` accepts, and so has all
code that the program can go on with. `Carries` says the same for a state of the machine. One
frame is left out: the last one, in which the end of an announced program waits. Below it there
is at most the mark that the whole program was closed. No rule but the one that takes the last
frame off the stack runs that code, so each rule keeps `Carries`. Nothing here depends on C5. -/
namespace Cringle.Tracked

/-- `ok` accepts each line of this program, and of all that it can go on with. -/
def Prog.hasOnly (ok : Nat → Prop) : Prog → Prop
  | .ret _ | .raise _ | .stop _ | .host | .ask .. => True
  | .code label => ok label
  | .acquire release => ∀ v, (release v).hasOnly ok
  | .bind p k => p.hasOnly ok ∧ ∀ v, (k v).hasOnly ok
  | .finalizer p | .call p | .scoped p | .forever p => p.hasOnly ok
  | .handle _ clause p => (∀ v, (clause v).hasOnly ok) ∧ p.hasOnly ok
  | .recover _ p k => p.hasOnly ok ∧ ∀ s, (k s).hasOnly ok
  | .tryCatch p k => p.hasOnly ok ∧ ∀ e, (k e).hasOnly ok
  | .tryFinally p c _ | .ensuring p c => p.hasOnly ok ∧ c.hasOnly ok

/-- The same for the code that waits in a frame. -/
def Frame.hasOnly (ok : Nat → Prop) : Frame → Prop
  | .next more => ∀ v, (more v).hasOnly ok
  | .handle _ _ answer => ∀ v, (answer v).hasOnly ok
  | .recover _ _ other => ∀ s, (other s).hasOnly ok
  | .tryCatch other => ∀ e, (other e).hasOnly ok
  | .tryFinally _ cleanup _ => cleanup.hasOnly ok
  | .guard _ _ owed | .cleaning _ _ owed _ _ => ∀ job ∈ owed, job.run.hasOnly ok
  | _ => True

/-- The same for the code that runs next. -/
def Mode.hasOnly (ok : Nat → Prop) : Mode → Prop
  | .ready p | .run p => p.hasOnly ok
  | .wait _ (some (_, release)) => ∀ v, (release v).hasOnly ok
  | _ => True

/-- What is below the last frame: nothing, or the mark that the whole program was closed. -/
inductive IsFloor : Stack → Prop
  | open_ : IsFloor []
  | closed (x : Exit) : IsFloor [.closer x]

/-- A stack whose code `ok` accepts, but for the last frame if that is still there. -/
inductive WaitsOnly (ok : Nat → Prop) (last : Val → Prog) : Stack → Prop
  | nil : WaitsOnly ok last []
  | last {k : Stack} : IsFloor k → WaitsOnly ok last (.next last :: k)
  | cons {f : Frame} {k : Stack} : f.hasOnly ok → WaitsOnly ok last k → WaitsOnly ok last (f :: k)

variable {ok : Nat → Prop} {last : Val → Prog}

theorem IsFloor.ends {k : Stack} (h : IsFloor k) : WaitsOnly ok last k := by
  cases h with
  | open_ => exact .nil
  | closed x => exact .cons (f := .closer x) trivial .nil

theorem WaitsOnly.find {k : Stack} (h : WaitsOnly ok last k) {f : Frame} (m : f ∈ k)
    (other : ∀ more, f ≠ .next more) : f.hasOnly ok := by
  induction h with
  | nil => exact absurd m List.not_mem_nil
  | last floor =>
    rcases List.mem_cons.mp m with rfl | m
    · exact absurd rfl (other _)
    · cases floor with
      | open_ => exact absurd m List.not_mem_nil
      | closed x => obtain rfl := List.mem_singleton.mp m; trivial
  | cons top _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact top
    · exact ih m

theorem ends_own {k : Stack} (h : WaitsOnly ok last k) (scope : Id) {job : Job}
    (code : job.run.hasOnly ok) : WaitsOnly ok last (State.own scope job k) := by
  induction h with
  | nil => exact .nil
  | last floor => cases floor <;> exact .last (by constructor)
  | @cons f k top _ ih =>
    refine .cons ?_ ih
    cases f with
    | guard id kind owed =>
      cases kind with
      | «scope» =>
        show ∀ j ∈ if id = scope then job :: owed else owed, j.run.hasOnly ok
        split
        · intro j m
          rcases List.mem_cons.mp m with rfl | m
          · exact code
          · exact top j m
        · exact top
      | _ => exact top
    | _ => exact top

/-- JavaScript replaces a close, and the callers stay closed. If that reaches the end of the
stack, the mark is what the last frame then has below it. -/
theorem ends_remember {k : Stack} (h : WaitsOnly ok last k) (x : Exit) :
    WaitsOnly ok last (remember x k) := by
  induction h with
  | nil => exact .cons (f := .closer x) trivial .nil
  | last floor => cases floor <;> exact .last (.closed _)
  | @cons f k top below ih =>
    unfold remember
    split
    · exact .cons top (.cons (f := .closedCallee x) trivial ih)
    · exact .cons top below
    all_goals first
      | exact .cons (f := .closer x) trivial (.cons top below)
      | exact .cons top ih

/-! ## The rules -/

/-- `ok` accepts all code that this state can still run, but for that of the last frame. -/
def Carries (ok : Nat → Prop) (last : Val → Prog) (s : State) : Prop :=
  WaitsOnly ok last s.stack ∧ s.mode.hasOnly ok

namespace State

/-- A rule that keeps the stack and runs no code. -/
def GoesOut (s s' : State) : Prop := s'.stack = s.stack ∧ ∃ o, s'.mode = .out o

theorem GoesOut.carries {s s' : State} (h : GoesOut s s') (ends : WaitsOnly ok last s.stack) :
    Carries ok last s' := by
  obtain ⟨stack, o, mode⟩ := h
  exact ⟨by rw [stack]; exact ends, by rw [mode]; trivial⟩

theorem note_stack (s : State) (es : List (Nat × Err)) : (s.note es).stack = s.stack := by
  suffices ∀ s : State, (es.foldl (fun s e => s.notice e.1) s).stack = s.stack from this s
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih => exact fun s => (ih _).trans (stack_notice s _)

theorem out_report (s : State) (e : Err) (x : Exit) :
    GoesOut s ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x) := ⟨note_stack _ _, _, rfl⟩

theorem out_look (s : State) (o : Out) : GoesOut s (s.look o) := by
  unfold look
  split <;> exact ⟨rfl, _, rfl⟩

theorem out_endBlock (s : State) (o : Out) : GoesOut s (s.endBlock o) := by
  unfold endBlock
  split
  · exact out_report s _ _
  · exact ⟨(out_report _ _ _).1.trans (note_stack s _), _, rfl⟩
  · exact out_look s _

theorem out_finish (s : State) (o : Out) (errors : List (Nat × Err)) :
    GoesOut s (s.finish o errors) := by
  unfold finish
  split
  · dsimp only
    split
    · exact ⟨(out_look _ _).1.trans (note_stack s _), (out_look _ _).2⟩
    · exact out_endBlock (s.throw _ _) _
  · exact out_endBlock s _

theorem carries_tidy {s : State} (h : WaitsOnly ok last s.stack) (id : Id) (kind : Kind)
    {owed : List Job} (code : ∀ job ∈ owed, job.run.hasOnly ok) (out : Out)
    (errors : List (Nat × Err)) : Carries ok last (s.tidy id kind owed out errors) := by
  unfold tidy
  cases owed with
  | nil => exact (out_finish (s.emit _) _ _).carries h
  | cons job rest =>
    exact ⟨.cons (f := .cleaning id kind rest out errors) (fun j m => code j (by simp [m])) h,
      code job (by simp)⟩

theorem carries_endFinally {s : State} (h : WaitsOnly ok last s.stack) (id : Id) (out : Out)
    (tail : Tail) (result : Out) : Carries ok last (s.endFinally id out tail result) := by
  have kept (o r : Out) (t : Tail) : WaitsOnly ok last (match o, r, t with
      | .leave x, .thrown .., _ | .leave x, .value _, .jumps => remember x s.stack
      | _, _, _ => s.stack) := by
    split <;> first | exact ends_remember h _ | exact h
  unfold endFinally
  dsimp only
  split
  · exact ⟨h, trivial⟩
  · exact ⟨kept _ _ _, trivial⟩
  · exact ⟨kept _ _ _, trivial⟩

theorem carries_recovered {s : State} (h : WaitsOnly ok last s.stack) (id : Id) (reason : Stop)
    (pick : Pick) {next : Stop → Prog} (code : ∀ s, (next s).hasOnly ok) :
    Carries ok last (s.recovered id reason pick next) := by
  unfold recovered
  dsimp only
  split
  · exact (out_endBlock ((s.emit [.closed id]).throw _ _) _).carries h
  · exact (out_report (s.emit [.closed id]) _ _).carries h
  · exact (out_look (s.emit [.closed id]) _).carries h
  · exact ⟨.cons (f := .replacement s.fresh) trivial h, code _⟩

/-- An outcome goes through a frame whose code `ok` accepts. -/
theorem carries_pass {s : State} (h : WaitsOnly ok last s.stack) (o : Out) {f : Frame}
    (top : f.hasOnly ok) : Carries ok last (s.pass o f) := by
  have caught (no : Nat) : WaitsOnly ok last (s.notice no).stack := by rw [stack_notice]; exact h
  have noted (es : List (Nat × Err)) : WaitsOnly ok last (s.note es).stack := by
    rw [note_stack]; exact h
  cases f with
  | guard id kind owed =>
    cases o with
    | thrown no e => exact carries_tidy (s := (s.notice no).emit _) (caught no) _ _ top _ _
    | _ => exact carries_tidy (s := s.emit _) h _ _ top _ _
  | cleaning id kind owed out errors =>
    cases o with
    | thrown no e =>
      cases out with
      | value v => exact carries_tidy (caught no) _ _ top _ _
      | _ => exact carries_tidy (noted _) _ _ top _ _
    | _ => cases out <;> exact carries_tidy h _ _ top _ _
  | recover id selects next =>
    cases o with
    | leave x =>
      cases x with
      | stop reason to =>
        show Carries ok last (if to = some id then _ else _ : State)
        split
        · exact carries_recovered h _ _ _ top
        · exact ⟨h, trivial⟩
      | _ => exact ⟨h, trivial⟩
    | _ => exact ⟨h, trivial⟩
  | inFinally => exact carries_endFinally h _ _ _ _
  | clause id =>
    cases o with
    | leave => exact ⟨h, trivial⟩
    | _ => exact (out_look (s.emit _) _).carries h
  | next more => cases o <;> first | exact ⟨h, top _⟩ | exact ⟨h, trivial⟩
  | tryCatch other => cases o <;> first | exact ⟨h, top _⟩ | exact ⟨h, trivial⟩
  | closer => cases o <;> first | exact ⟨noted _, trivial⟩ | exact ⟨h, trivial⟩
  | tryFinally id cleanup tail => exact ⟨.cons (f := .inFinally id o tail) trivial h, top⟩
  | _ => cases o <;> exact ⟨h, trivial⟩

theorem carries_start {s : State} (h : WaitsOnly ok last s.stack) (breaks : Option Err)
    {opens : Option (Id × (Val → Prog))} {by_ : By}
    (code : ∀ id, (Mode.wait id opens).hasOnly ok) :
    Carries ok last (s.start breaks opens by_) := by
  unfold start
  split
  · exact (out_report s _ _).carries h
  · exact (out_look s _).carries h
  · exact ⟨h, trivial⟩
  · exact ⟨h, code _⟩

theorem carries_unanswered {s : State} (h : WaitsOnly ok last s.stack) :
    Carries ok last s.unanswered := by
  unfold unanswered
  split
  · exact carries_start h _ fun _ => trivial
  · exact ⟨h, trivial⟩

theorem carries_reserve {s : State} (h : WaitsOnly ok last s.stack) {next : Id → State}
    (goes : ∀ id, Carries ok last (next id)) : Carries ok last (s.reserve next) := by
  unfold reserve
  dsimp only
  split
  · exact (out_report s _ _).carries h
  · exact goes _
  · exact carries_unanswered h

theorem carries_begin {s : State} (h : WaitsOnly ok last s.stack) (breaks : Option Err) {p : Prog}
    (code : p.hasOnly ok) : Carries ok last (s.begin breaks p) := by
  cases p with
  | ret | code | raise => exact ⟨h, trivial⟩
  | stop reason =>
    show Carries ok last (s.stop reason)
    unfold stop
    dsimp only
    split
    · exact (out_report s _ _).carries h
    all_goals exact ⟨h, trivial⟩
  | host => exact carries_start h _ fun _ => trivial
  | ask key v =>
    show Carries ok last (s.ask key v)
    unfold ask
    dsimp only
    split
    · exact (out_report s _ _).carries h
    · rename_i id _ clause _ found
      have top : Frame.hasOnly ok (.handle id _ clause) :=
        h.find (stands_of_found found) (by simp)
      exact ⟨.cons (f := .clause id) trivial h, top v⟩
    · exact carries_unanswered h
  | acquire release => exact carries_reserve h fun _ => carries_start h _ fun _ => code
  | finalizer c => exact carries_reserve h fun scope => ⟨ends_own h _ code, trivial⟩
  | bind p k => exact ⟨.cons (f := .next k) code.2 h, code.1⟩
  | call p => exact ⟨.cons (f := .callee s.fresh) trivial h, code⟩
  | handle key c p => exact ⟨.cons (f := .handle s.fresh key c) code.1 h, code.2⟩
  | recover selects p k => exact ⟨.cons (f := .recover s.fresh selects k) code.2 h, code.1⟩
  | tryCatch p k => exact ⟨.cons (f := .tryCatch k) code.2 h, code.1⟩
  | tryFinally p c tail => exact ⟨.cons (f := .tryFinally s.fresh c tail) code.2 h, code.1⟩
  | ensuring p c =>
    refine ⟨.cons (f := .guard s.fresh .ensuring [⟨none, c⟩]) (fun job m => ?_) h, code.1⟩
    obtain rfl := List.mem_singleton.mp m
    exact code.2
  | «scoped» p =>
    exact ⟨.cons (f := .guard s.fresh .scope []) (fun _ m => absurd m List.not_mem_nil) h, code⟩
  | forever p => exact ⟨.cons (f := .next fun _ => .forever p) (fun _ => code) h, code⟩

theorem carries_answer {s : State} (h : WaitsOnly ok last s.stack) {step : Id}
    {opens : Option (Id × (Val → Prog))} (mode : s.mode = .wait step opens)
    (code : s.mode.hasOnly ok) (reply : Reply) :
    Carries ok last (s.answer step opens reply) := by
  cases reply with
  | pending => exact ⟨h, code⟩
  | ok v =>
    cases opens with
    | none => exact (out_look (s.emit _) _).carries h
    | some pair =>
      rw [mode] at code
      exact (out_look (State.emit { s.emit [.ended step (.ok v)] with
        stack := own pair.1 ⟨step, pair.2 v⟩ s.stack } [.owned step pair.1]) _).carries
        (ends_own h _ (code v))
  | fail e =>
    unfold answer
    dsimp only
    split
    · split
      · exact (out_look (s.emit _) _).carries h
      · exact (out_look ((s.emit [.ended step (.fail e)]).throw e .host) _).carries h
    · exact ⟨h, trivial⟩

end State
end Cringle.Tracked
