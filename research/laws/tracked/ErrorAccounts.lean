import CaughtErrors
import ReaderFrames
/-! Three lists of errors, and how they fit together.

The reader of a trace lists each error that the library has caught and that nothing stands for
yet. The machine notes only those that already belong to the exit. The others wait: one is on its
way out, or a block keeps it until its cleanup is over. `Accounts` says that the reader's list has
exactly the noted errors and the waiting ones that were caught, and that the reader and the
machine both keep the order in which the library caught them. So once nothing waits, the two
lists are the same. This file is about lists only: it knows no step of the machine. -/
namespace Cringle.Tracked

/-- The error that is on its way out, if there is one. -/
def Out.errors : Out → List (Nat × Err)
  | .thrown no e => [(no, e)]
  | _ => []

/-- The errors that wait in this frame: one that goes on after the cleanup, or those that a
`CleanupError` will stand for. -/
def Frame.waiting : Frame → List (Nat × Err)
  | .inFinally _ out _ => out.errors
  | .cleaning _ _ _ (.value _) errors => errors
  | .cleaning _ _ _ out _ => out.errors
  | _ => []

def waitingIn (k : Stack) : List (Nat × Err) := k.flatMap Frame.waiting

theorem waitingIn_cons (f : Frame) (k : Stack) : waitingIn (f :: k) = f.waiting ++ waitingIn k :=
  rfl

theorem numbersIn_eq (k : Stack) : numbersIn k = (waitingIn k).map (·.1) := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    rw [waitingIn_cons, List.map_append, ← ih]
    cases f with
    | inFinally id out => cases out <;> rfl
    | cleaning id kind owed out errors =>
      cases out <;> simp [numbersIn, failedOf, Out.numbers, Frame.waiting, Out.errors]
    | _ => rfl

theorem waitingIn_own (scope : Id) (job : Job) (k : Stack) :
    waitingIn (State.own scope job k) = waitingIn k := by
  induction k with
  | nil => rfl
  | cons f k ih =>
    refine Eq.trans ?_ (congrArg (f.waiting ++ ·) ih)
    show Frame.waiting _ ++ _ = _
    congr 1
    cases f with
    | guard id kind owed => cases kind <;> rfl
    | _ => rfl

theorem waitingIn_remember (x : Exit) (k : Stack) : waitingIn (remember x k) = waitingIn k := by
  induction k with
  | nil => rfl
  | cons f k ih => cases f <;> simp_all [remember, waitingIn, Frame.waiting]

/-- These errors are in the order in which the library caught them, and none is listed twice. -/
def InOrder (noticed : List Nat) (errors : List (Nat × Err)) : Prop :=
  errors.Pairwise fun a b => noticed.idxOf a.1 < noticed.idxOf b.1

/-- Two lists in the order of the library with the same errors are the same list. -/
theorem InOrder.unique {noticed : List Nat} {a b : List (Nat × Err)} (ha : InOrder noticed a)
    (hb : InOrder noticed b) (same : a.Perm b) : a = b :=
  same.eq_of_pairwise (fun _ _ _ _ h h' => absurd (Nat.lt_trans h h') (Nat.lt_irrefl _)) ha hb

theorem InOrder.numbers {noticed : List Nat} {errors : List (Nat × Err)}
    (h : InOrder noticed errors) : (errors.map (·.1)).Nodup :=
  List.pairwise_map.mpr (h.imp fun lt same => absurd (same ▸ lt) (Nat.lt_irrefl _))

theorem InOrder.grow {noticed : List Nat} {errors : List (Nat × Err)}
    (h : InOrder noticed errors) (caught : Caught noticed errors) (more : List Nat) :
    InOrder (noticed ++ more) errors :=
  h.imp_of_mem fun a b lt => by
    simpa [List.idxOf_append, caught _ a, caught _ b] using lt

/-- `listed` is the reader's list, `noted` the machine's, and `waiting` has the errors that are
still on their way, caught or not. -/
structure Accounts (listed noted waiting : List (Nat × Err)) (noticed : List Nat) : Prop where
  caught : Caught noticed listed
  inOrder : InOrder noticed listed
  ordered : InOrder noticed noted
  same : listed.Perm (noted ++ waiting.filter (·.1 ∈ noticed))

namespace Accounts
variable {listed noted waiting waiting' : List (Nat × Err)} {noticed : List Nat}

theorem nothing : Accounts [] [] [] [] := ⟨by simp [Caught], .nil, .nil, by simp⟩

/-- Once nothing waits, the machine has the list of the reader. -/
theorem settle (h : Accounts listed noted [] noticed) : listed = noted :=
  h.inOrder.unique h.ordered (by simpa using h.same)

/-- An error that waits and was caught is one that the reader lists. -/
theorem lists (h : Accounts listed noted waiting noticed) {e : Nat × Err} (waits : e ∈ waiting)
    (caught : e.1 ∈ noticed) : e ∈ listed :=
  h.same.mem_iff.mpr (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨waits, by simpa⟩)))

theorem notedCaught (h : Accounts listed noted waiting noticed) : Caught noticed noted :=
  fun e m => h.caught e (h.same.mem_iff.mpr (List.mem_append.mpr (.inl m)))

theorem perm (h : Accounts listed noted waiting noticed) (p : waiting.Perm waiting') :
    Accounts listed noted waiting' noticed :=
  ⟨h.caught, h.inOrder, h.ordered, h.same.trans ((p.filter _).append_left _)⟩

/-- A new error is on its way, and the library has not caught it. -/
theorem raise (h : Accounts listed noted waiting noticed) {no : Nat} (e : Err)
    (new : no ∉ noticed) : Accounts listed noted ((no, e) :: waiting) noticed :=
  ⟨h.caught, h.inOrder, h.ordered, by simpa [new] using h.same⟩

/-- The library catches an error that is on its way. -/
theorem notice {no : Nat} {e : Err} (h : Accounts listed noted ((no, e) :: waiting) noticed)
    (new : no ∉ noticed) (other : ∀ e' ∈ waiting, e'.1 ≠ no) :
    Accounts (listed ++ [(no, e)]) noted ((no, e) :: waiting) (noticed ++ [no]) := by
  refine ⟨?_, ?_, h.ordered.grow h.notedCaught _, ?_⟩
  · intro e' m
    rcases List.mem_append.mp m with m | m
    · exact List.mem_append.mpr (.inl (h.caught e' m))
    · simp_all
  · refine List.pairwise_append.mpr ⟨h.inOrder.grow h.caught _, List.pairwise_singleton _ _, ?_⟩
    intro a m b m'
    obtain rfl := List.mem_singleton.mp m'
    have := List.idxOf_lt_length_iff.mpr (h.caught a m)
    simpa [List.idxOf_append, h.caught a m, new] using this
  · have keeps : waiting.filter (·.1 ∈ noticed ++ [no]) = waiting.filter (·.1 ∈ noticed) :=
      List.filter_congr fun e' m => by simp [other e' m]
    have same : listed.Perm (noted ++ waiting.filter (·.1 ∈ noticed)) := by
      simpa [new] using h.same
    rw [List.filter_cons_of_pos (by simp), keeps]
    exact (List.perm_append_singleton _ _).trans ((same.cons _).trans List.perm_middle.symm)

/-- Errors that were caught no longer wait: the machine notes them, and sorts them in. -/
theorem note {errors : List (Nat × Err)}
    (h : Accounts listed noted (errors ++ waiting) noticed) (all : Caught noticed errors) :
    Accounts listed ((noted ++ errors).mergeSort fun a b =>
      noticed.idxOf a.1 ≤ noticed.idxOf b.1) waiting noticed := by
  have same : listed.Perm ((noted ++ errors) ++ waiting.filter (·.1 ∈ noticed)) := by
    have keeps : errors.filter (·.1 ∈ noticed) = errors :=
      List.filter_eq_self.mpr fun e m => by simpa using all e m
    simpa [List.filter_append, keeps] using h.same
  have sorts := List.mergeSort_perm (noted ++ errors) fun a b =>
    noticed.idxOf a.1 ≤ noticed.idxOf b.1
  refine ⟨h.caught, h.inOrder, ?_, same.trans (sorts.symm.append_right _)⟩
  have once : (((noted ++ errors).mergeSort fun a b =>
      noticed.idxOf a.1 ≤ noticed.idxOf b.1).map (·.1)).Nodup := by
    refine (sorts.map _).nodup_iff.mpr ?_
    have := (same.map (·.1)).nodup_iff.mp h.inOrder.numbers
    rw [List.map_append] at this
    exact (List.nodup_append.mp this).1
  have sorted := List.pairwise_mergeSort (le := fun a b : Nat × Err =>
    decide (noticed.idxOf a.1 ≤ noticed.idxOf b.1))
    (fun a b c h h' => by simp only [decide_eq_true_eq] at *; exact Nat.le_trans h h')
    (fun a b => by simpa using Nat.le_total _ _) (noted ++ errors)
  refine (sorted.and (List.pairwise_map.mp once)).imp_of_mem fun {a b} ma mb ⟨le, ne⟩ => ?_
  have mem (e : Nat × Err) (m : e ∈ (noted ++ errors).mergeSort fun a b =>
      noticed.idxOf a.1 ≤ noticed.idxOf b.1) : e.1 ∈ noticed := by
    rcases List.mem_append.mp (sorts.mem_iff.mp m) with m | m
    · exact h.notedCaught e m
    · exact all e m
  refine Nat.lt_of_le_of_ne (by simpa using le) fun eq => ne ?_
  have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem a ma))
  have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem b mb))
  simp_all

/-- Errors that something else stands for from now on wait no longer, and leave the list. -/
theorem drop {gone : List (Nat × Err)} {keep : Nat × Err → Bool}
    (h : Accounts listed noted (gone ++ waiting) noticed)
    (keeps : ∀ e, keep e = true ↔ e.1 ∉ gone.map (·.1)) :
    Accounts (listed.filter keep) noted waiting noticed := by
  refine ⟨fun e m => h.caught e (List.mem_filter.mp m).1, h.inOrder.filter _, h.ordered, ?_⟩
  have once := (h.same.map (·.1)).nodup_iff.mp h.inOrder.numbers
  have same := h.same.filter keep
  have out : (gone.filter (·.1 ∈ noticed)).filter keep = [] := by
    refine List.filter_eq_nil_iff.mpr fun e m => ?_
    rw [keeps]
    exact fun no => no (List.mem_map_of_mem (List.mem_filter.mp m).1)
  have stays (l : List (Nat × Err)) (all : Caught noticed l)
      (apart : ∀ a ∈ l, ∀ b ∈ gone.filter (·.1 ∈ noticed), a.1 ≠ b.1) : l.filter keep = l := by
    refine List.filter_eq_self.mpr fun e m => (keeps e).mpr fun m' => ?_
    obtain ⟨g, m', same⟩ := List.mem_map.mp m'
    exact apart e m g (List.mem_filter.mpr ⟨m', by simpa [same] using all e m⟩) same.symm
  simp only [List.filter_append, List.map_append, List.nodup_append, List.mem_append,
    List.mem_map] at once same
  rwa [out, List.nil_append, stays noted h.notedCaught fun a m b m' =>
      once.2.2 _ ⟨a, m, rfl⟩ _ (.inl ⟨b, m', rfl⟩),
    stays _ (fun e m => by simpa using (List.mem_filter.mp m).2) fun a m b m' same =>
      once.2.1.2.2 _ ⟨b, m', rfl⟩ _ ⟨a, m, rfl⟩ same.symm] at same

end Accounts
end Cringle.Tracked
