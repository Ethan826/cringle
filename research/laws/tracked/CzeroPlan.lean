import CzeroShape
/-! The parts of the proof of C0, one statement for each construct, and C0 from all of them. -/
namespace Cringle.Tracked.Meaning

/-- `p` fits with one more input, if every piece does with fewer. -/
def Next (p : Prog) : Prop := ∀ most, Pieces most → PieceAt (most + 1) p

def LinesFit : Prop := (∀ v, Next (.ret v)) ∧ (∀ label, Next (.code label)) ∧ ∀ e, Next (.raise e)
def StopFits : Prop := ∀ s, Next (.stop s)
def HostFits : Prop := Next .host
def AcquireFits : Prop := ∀ release, Next (.acquire release)
def FinalizerFits : Prop := ∀ cleanup, Next (.finalizer cleanup)
def AskFits : Prop := ∀ key v, Next (.ask key v)
def BindFits : Prop := ∀ first next, Next (.bind first next)
def ForeverFits : Prop := ∀ p, Next (.forever p)
def TryCatchFits : Prop := ∀ p next, Next (.tryCatch p next)
def CallFits : Prop := ∀ p, Next (.call p)
def HandleFits : Prop := ∀ key clause p, Next (.handle key clause p)
def RecoverFits : Prop := ∀ selects p next, Next (.recover selects p next)
def TryFinallyFits : Prop := ∀ p cleanup tail, Next (.tryFinally p cleanup tail)
def EnsuringFits : Prop := ∀ p cleanup, Next (.ensuring p cleanup)
def ScopedFits : Prop := ∀ p, Next (.scoped p)

/-- With no input left, every piece says that the trace is over. -/
def NoInput : Prop := Pieces 0

/-- The start and the end of the run, around a whole program that fits. -/
def WholeRunFits : Prop := (∀ most, Pieces most) → C0

/-- C0 follows from its parts. -/
theorem czero_of_parts (none_ : NoInput) (lines : LinesFit) (stop : StopFits) (host : HostFits)
    (acquire : AcquireFits) (finalizer : FinalizerFits) (ask : AskFits) (bind : BindFits)
    (forever_ : ForeverFits) (tryCatch : TryCatchFits) (call : CallFits) (handle : HandleFits)
    (recover : RecoverFits) (tryFinally : TryFinallyFits) (ensuring_ : EnsuringFits)
    (scope : ScopedFits) (whole : WholeRunFits) : C0 := by
  refine whole fun most => ?_
  induction most with
  | zero => exact none_
  | succ most ih =>
    intro p
    cases p with
    | ret v => exact lines.1 v most ih
    | code label => exact lines.2.1 label most ih
    | raise e => exact lines.2.2 e most ih
    | stop s => exact stop s most ih
    | host => exact host most ih
    | ask key v => exact ask key v most ih
    | acquire r => exact acquire r most ih
    | finalizer c => exact finalizer c most ih
    | bind a b => exact bind a b most ih
    | call p => exact call p most ih
    | handle k c p => exact handle k c p most ih
    | recover s p n => exact recover s p n most ih
    | tryCatch p n => exact tryCatch p n most ih
    | tryFinally p c t => exact tryFinally p c t most ih
    | ensuring p c => exact ensuring_ p c most ih
    | «scoped» p => exact scope p most ih
    | forever p => exact forever_ p most ih

end Cringle.Tracked.Meaning
