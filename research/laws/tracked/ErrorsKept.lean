import ErrorsTold
/-! Each rule for the end of a block keeps `Told`, for the first three parts of C4.

`KeepsErrors` is what holds between two steps: `Told`, and no `CleanupError` is due. The lemmas go
from the inside out: the end of a closing program's block, the end of a cleanup, one piece of
cleanup, and an outcome that goes through any frame. -/
namespace Cringle.Tracked

/-! ## When a `CleanupError` is due -/

theorem reachEnd_quiet {now : Now} (h : now.isQuiet) : now.reachEnd.isQuiet := by
  unfold Now.reachEnd
  dsimp only
  split <;> (try split) <;> (try simp only [Bool.false_or]) <;> (try split) <;>
    first | exact h | (intro _ way; simp at way)

theorem before_quiet {now : Now} (h : now.isQuiet) (e : Event) : (now.before e).isQuiet := by
  cases e <;> first | exact h | exact reachEnd_quiet h

theorem run_quiet (now : Now) : now.run.isQuiet := by
  unfold Now.run; split <;> simp [Now.isQuiet]

theorem throw_quiet (now : Now) (no : Nat) (e : Err) (by_ : By) :
    (now.throw no e by_).isQuiet := by
  unfold Now.throw
  split <;> (try split) <;> simp [Now.isQuiet]

/-- Only the end of a block makes a `CleanupError` due. -/
theorem react_quiet {now : Now} (h : now.isQuiet) {e : Event}
    (other : ∀ b kind how, e ≠ .left b kind how) : (now.react e).isQuiet := by
  have b := before_quiet h e
  unfold Now.react
  generalize now.before e = now at b
  cases e with
  | left => exact absurd rfl (other _ _ _)
  | raised => exact throw_quiet _ _ _ _
  | code | enter | asked => exact run_quiet _
  | noticed => simp only [Now.next, Now.notice]; split <;> first | exact b | simp [Now.isQuiet]
  | seen =>
    simp only [Now.next, Now.look]
    split <;> first | exact b | simp [Now.isQuiet, Now.forget]
  | ended _ reply => cases reply <;> simp [Now.next, Now.isQuiet]
  | start | owned | settled | cancel | answered => exact b
  | _ => simp [Now.next, Now.isQuiet, Now.forget]

/-- The end of a block without cleanup of the library makes none due. -/
theorem leave_quiet {now : Now} (h : now.isQuiet) (how : Ending)
    (top : ∀ b kind out failed rest, now.layers = .cleaning b kind out failed :: rest →
      kind = .plain) : (now.leave how).isQuiet := by
  have after (out : Out) : ∀ err, Way.after out ≠ .fails err .library := by
    cases out <;> simp [Way.after]
  unfold Now.leave
  split
  · intro err
    dsimp only
    split
    · exact h err
    · simp
  · split <;> first | exact h | exact after _
  · rename_i layers; cases top _ _ _ _ _ layers; simp_all
  · exact after _
  · exact h

def State.isQuiet (s : State) : Prop := (read s.trace).isQuiet

theorem quiet_emit {s : State} (h : s.isQuiet) {e : Event}
    (other : ∀ b kind how, e ≠ .left b kind how := by simp) : (s.emit [e]).isQuiet := by
  unfold State.isQuiet
  rw [read_emit]
  exact react_quiet h other

theorem quiet_notice {s : State} (h : s.isQuiet) (no : Nat) : (s.notice no).isQuiet := by
  unfold State.notice
  split
  · exact h
  · exact quiet_emit (s := { s with noticed := s.noticed ++ [no] }) h

theorem quiet_report {s : State} (h : s.isQuiet) (e : Err) (x : Exit) :
    ((({ s with fresh := s.fresh + 1 }.emit [.raised s.fresh e .library]).note
      [(s.fresh, e)]).leave x).isQuiet :=
  quiet_notice (quiet_emit (s := { s with fresh := s.fresh + 1 }) h) s.fresh

theorem quiet_look {s : State} (h : s.isQuiet) (o : Out) : (s.look o).isQuiet := by
  unfold State.look
  split <;> first | exact h | exact quiet_emit h

/-- What holds between two steps, beside `InStep`. -/
def KeepsErrors (s : State) : Prop := TellsAll s ∧ s.isQuiet

theorem keeps_look {s : State} {o : Out} (h : Told s o.errors) (passes : State.Passes s o)
    (quiet : s.isQuiet) : KeepsErrors (s.look o) := ⟨h.look passes, quiet_look quiet o⟩

/-! ## Blocks end -/

theorem fair_report {now : Now} (easy : now.isEasy) (no : Nat) {e : Err}
    (refusal : e = .refused ∨ e = .endedEarly) : isFair now (.raised no e .library) = true := by
  rcases refusal with rfl | rfl <;> exact fair_of (isPassed_easy easy (by simp) (by simp))

theorem fair_thrown {now : Now} (easy : now.isEasy) (no : Nat) (e : Err) {by_ : By}
    (other : by_ ≠ .library) : isFair now (.raised no e by_) = true := by
  refine fair_of (isPassed_easy easy (by simp) (by rintro _ _ _ ⟨⟩; exact other rfl)) ⟨rfl, ?_⟩
  unfold staysInside
  split <;> simp_all

theorem keeps_endBlock {s : State} {out : Out} (h : Told s out.errors)
    (passes : State.Passes s out) (quiet : s.isQuiet) : KeepsErrors (s.endBlock out) := by
  unfold State.endBlock
  split
  · have mid := passes.1
    exact ⟨h.report mid _ .endedEarly
      (fair_report (easy_of_way mid.at_.1 (.inl rfl)) _ (.inr rfl)) (by simp),
      quiet_report quiet _ _⟩
  · rename_i no e _
    have mid : Mid s (.throws no e) [no] := passes
    have other := other_number mid
    have told := h.notice (.inl mid.at_.1) other
    have noted := h.note (.inl mid.at_.1) other
    obtain ⟨way, error, mid', _⟩ := State.mid_notice mid (.inl rfl)
    have mid'' : Mid (s.note [(no, e)]) way [] :=
      ⟨mid'.at_, mid'.canceled, mid'.sound, mid'.tracks.mono (List.sublist_cons_self _ _)⟩
    refine ⟨noted.report mid'' _ .endedEarly ?_ (by simp),
      quiet_report (s := s.note [(no, e)]) (quiet_notice quiet no) _ _⟩
    have caught := told.hasCaught (e := (no, e)) (by simp) (State.noticed_notice s no).2
    refine fair_of (now := read (s.notice no).trace) ?_
    rcases error with rfl | rfl <;> simp [isPassed, mid'.at_.1, caught]
  · exact keeps_look h passes quiet

/-- The errors that a block holds while it cleans up. -/
def heldBy (out : Out) (errors : List (Nat × Err)) : List (Nat × Err) :=
  (Frame.cleaning 0 .scope [] out errors).waiting

/-- Errors after a success become one, or the runner sees the cancellation instead. -/
theorem keeps_finish {s : State} {out : Out} {errors : List (Nat × Err)}
    (tidied : State.Tidied s out errors) (h : Told s (heldBy out errors))
    (caught : ∀ v, out = .value v → Caught s.noticed errors)
    (quiet : (∀ v, out = .value v → errors = []) → s.isQuiet) :
    KeepsErrors (s.finish out errors) := by
  by_cases some : ∃ v first more, out = .value v ∧ errors = first :: more
  · obtain ⟨v, first, more, rfl, rfl⟩ := some
    obtain ⟨bare, mid⟩ := tidied
    generalize errors_ : first :: more = errors at *
    have h : Told s errors := h
    have way := mid.at_.1
    have layers := mid.canLook
    unfold State.finish
    subst errors_
    dsimp only
    generalize errors_ : first :: more = errors at *
    split
    · rename_i sees
      obtain ⟨aborted, free⟩ := Bool.and_eq_true_iff.mp sees
      obtain ⟨reason, aborted⟩ := Option.isSome_iff_exists.mp aborted
      have noted := h.noteAll (caught v rfl)
      obtain ⟨trace, stack, aborted'⟩ := State.note_caught (caught v rfl)
      have canceled := mid.canceled.trans aborted
      have looks : (s.note errors).look (.value v) =
          ((s.note errors).emit [.seen]).leave (.cancelled reason) := by
        unfold State.look; rw [aborted', aborted, stack, free]
      have reads : (read (s.note errors).trace).react .seen =
          { read s.trace with seen := true, way := .leaves (.cancelled reason) } := by
        rw [trace]; simp [Now.react, Now.before, Now.next, Now.look, canceled, way]
      rw [looks]
      refine ⟨(noted.event (e := .seen) (fair_of ?_) ?_).of (.refl _), ?_⟩
      · show isPassed (read (s.note errors).trace) .seen = true
        rw [trace]
        simp [isPassed, way, isDue, canceled, layers, free]
      · rw [reads, trace]
      · show (read ((s.note errors).emit [.seen]).trace).isQuiet
        rw [read_emit]
        show ((read (s.note errors).trace).react .seen).isQuiet
        rw [reads]
        simp [Now.isQuiet]
    · rename_i rests
      have rests : ((read s.trace).canceled.isSome && canLook (read s.trace).layers) = false := by
        rw [mid.canceled, layers]; simpa using rests
      have fair : isFair (read s.trace)
          (.raised s.fresh (.cleanup v (errors.map (·.1))) .library) = true := by
        refine fair_of ?_
        cases canceled : (read s.trace).canceled <;>
          simp_all [isPassed, isDue]
      have accounts := h.accounts.drop (keep := fun e => !(errors.map (·.1)).contains e.1)
        (by simp)
      have told : Told (s.throw (.cleanup v (errors.map (·.1))) .library)
          [(s.fresh, .cleanup v (errors.map (·.1)))] := by
        refine ⟨?_, ?_⟩
        · show follow _ (s.trace ++ [_]) = true
          rw [follow_snoc (fun before e _ => isFair before e), h.fair]
          exact fair
        · have reads : (read (s.throw (.cleanup v (errors.map (·.1))) .library).trace).errors =
              (read s.trace).errors.filter fun e => !(errors.map (·.1)).contains e.1 := by
            show (read (s.trace ++ [_])).errors = _
            rw [read_snoc]
            simp only [Now.react, Now.before, Now.next, Now.throw, run_errors]
          rw [reads]
          exact accounts.raise _ fun m => Nat.lt_irrefl _ (mid.tracks.usedBefore _ m)
      refine keeps_endBlock (out := .thrown _ _) told (State.mid_throw mid (by simp) (by simp)
        (by simp [isRefusal]) (.inr ⟨rfl, v, rfl⟩)) ?_
      show (read (s.trace ++ [_])).isQuiet
      rw [read_snoc]
      exact throw_quiet _ _ _ _
  · have none : ∀ v, out = .value v → errors = [] := by
      rintro v rfl
      cases errors with
      | nil => rfl
      | cons e es => exact absurd ⟨v, e, es, rfl, rfl⟩ some
    have same : heldBy out errors = out.errors := by
      cases out with
      | value v => rw [none v rfl]; rfl
      | _ => rfl
    have passes : State.Passes s out := by
      cases out with
      | value v => obtain rfl := none v rfl; exact tidied
      | _ => exact tidied
    have ends : s.finish out errors = s.endBlock out := by
      cases out with
      | value v => rw [none v rfl]; rfl
      | _ => rfl
    exact ends ▸ keeps_endBlock (same ▸ h) passes (quiet none)

theorem keeps_tidy {s : State} {id : Id} {kind : Kind} {owed : List Job} {out : Out}
    {errors : List (Nat × Err)} (h : Told s (heldBy out errors)) (quiet : s.isQuiet)
    (cleaned : State.Cleaned s (.cleaning id kind owed out errors))
    (caught : ∀ v, out = .value v → Caught s.noticed errors) :
    KeepsErrors (s.tidy id kind owed out errors) := by
  have easy := easy_of_way cleaned.at_.1 (.inl rfl)
  unfold State.tidy
  cases owed with
  | nil =>
    obtain ⟨top, rest, layers, plainly, _⟩ := State.layers_cons cleaned.at_.2
    obtain ⟨failed, rfl, failed_⟩ := State.plainly_cleaning plainly
    have librarys : kind.isLibrarys = true := by
      have := cleaned.sound
      simp_all [isSound]
    have reads : (read s.trace).react (.left id kind .finished) = _ :=
      State.leave_cleaned layers librarys
    have tidied := State.tidied cleaned
    refine keeps_finish tidied (h.event (fair_of (isPassed_easy easy (by simp) (by simp))) ?_)
      caught fun none => ?_
    · rw [reads]; exact reachEnd_errors _
    · unfold State.isQuiet
      rw [read_emit]
      refine (show ([Event.left id kind .finished].foldl Now.react (read s.trace)) = _ from
        reads) ▸ ?_
      cases out with
      | value v =>
        rw [failed_ v rfl, none v rfl]
        simp [Now.isQuiet, State.afterCleanup, failedOf, Way.after]
      | _ => simp [Now.isQuiet, State.afterCleanup, Way.after]
  | cons job rest =>
    show Told ((s.emit (job.resource.toList.map (.release · id))).push _ _) [] ∧
      (s.emit (job.resource.toList.map (.release · id))).isQuiet
    cases job.resource with
    | none => exact ⟨h.of (.of_eq (by cases out <;> rfl)) (by simp [State.push, State.go,
        State.emit]), by simpa [State.emit, State.isQuiet] using quiet⟩
    | some r => exact ⟨(h.easy (e := .release r id) easy rfl).of
        (.of_eq (by cases out <;> rfl)), quiet_emit quiet⟩

/-! ## An outcome goes through one frame -/

/-- Events that an error may meet on its way, where the library has not caught it. -/
def isMild : Event → Bool
  | .left _ kind _ | .clean _ kind _ => !kind.isLibrarys
  | .answered .. | .caught _ => true
  | _ => false

theorem fair_mild {now : Now} {o : Out} (way : now.way = .after o) {e : Event}
    (mild : isMild e = true) : isFair now e = true := by
  refine fair_of ?_ (by cases e <;> first | exact ⟨rfl, rfl⟩ | simp [isMild] at mild)
  cases o <;> cases e <;> simp_all [isPassed, isMild, Way.after]

theorem leave_errors (now : Now) : (now.leave .finished).errors = now.errors := by
  unfold Now.leave
  split <;> (try split) <;> first | rfl | simp_all

/-- A block without cleanup of its own ends, and the outcome goes on. -/
theorem keeps_left {s : State} {f : Frame} {o : Out} {id : Id} {kind : Kind} {below : List Layer}
    (h : Told s o.errors) (quiet : s.isQuiet) (reaches : State.Reaches s f o)
    (layers : layersOf (f :: s.stack) = .body id kind :: below) (plain : kind.isLibrarys = false) :
    KeepsErrors ({ s with mode := .out o }.emit [.left id kind .finished]) := by
  refine ⟨(h.event (e := .left id kind .finished) (fair_mild reaches.at_.1 (by simp [isMild,
    plain])) ((leave_errors _).trans (reachEnd_errors _))).of (.refl _), ?_⟩
  show (read (s.trace ++ [_])).isQuiet
  rw [read_snoc]
  refine leave_quiet (reachEnd_quiet quiet) _ fun b kind out failed rest top => ?_
  have := reaches.at_.2.symm.trans (congrArg (List.map Layer.plainly) top)
  simp [layers, Layer.plainly] at this

theorem keeps_recovered {s : State} {id : Id} {selects : Stop → Pick} {next : Stop → Prog}
    {reason : Stop} {x : Exit} (pick : Pick) (h : Told s []) (quiet : s.isQuiet)
    (reaches : State.Reaches s (.recover id selects next) (.leave x)) :
    KeepsErrors (s.recovered id reason pick next) := by
  have told := h.easy (e := .closed id) (easy_of_way reaches.at_.1 (.inr (.inr ⟨x, rfl⟩))) rfl
  have quiet : (s.emit [.closed id]).isQuiet := quiet_emit quiet
  have mid := State.mid_closed reaches
  have bare : isBare s.stack = true := by simpa [isSound] using And.left (by
    simpa [isSound] using reaches.sound : isBare s.stack = true ∧ isSound s.stack = true)
  have easy := easy_of_way mid.at_.1 (.inl rfl)
  unfold State.recovered
  dsimp only
  split
  · exact keeps_endBlock (out := .thrown _ _) (told.throw mid _ .code
      (fair_thrown easy _ _ (by simp)) (by simp))
      (State.mid_throw_running mid _ .code (by simp) (by simp [isRefusal]) (by simp))
      (quiet_emit quiet)
  · exact ⟨told.report mid _ .endedEarly (fair_report easy _ (.inr rfl)) (by simp),
      quiet_report quiet _ _⟩
  · exact keeps_look (o := .value 0) told ⟨mid, bare⟩ quiet
  · exact ⟨(told.easy (e := .enter (s.emit [.closed id]).fresh .replacement) easy rfl).of
      (.refl _), quiet_emit quiet⟩

end Cringle.Tracked
