import CzeroLines
import CzeroHandle
import CzeroAsk
import CzeroTryCatch
import CzeroTryFinally
import CzeroCall
import CzeroRecover
import CzeroScoped
import CzeroWhole
/-! C0 holds: a run does what its program says. CzeroPlan.lean derives it from one statement for
each construct, and the files imported here prove those. -/
namespace Cringle.Tracked.Meaning

theorem doesWhatItSays_always : C0 :=
  czero_of_parts noInput linesFit stopFits hostFits acquireFits finalizerFits askFits bindFits
    foreverFits tryCatchFits callFits handleFits recoverFits tryFinallyFits ensuringFits scopedFits
    wholeRunFits

end Cringle.Tracked.Meaning
