import Moduli2Defs
import OwnerModuliHyps

/-!
Audit composition for Moduli2: the five hypotheses of `Moduli2.Main` are those of `Moduli.Main`, each
from a statement that is already kernel-checked (`OwnerModuliHyps`). `final` is the whole composition with the
stage's target as a variable.
-/

namespace OwnerModuli2Hyps

/-- The stage's target, applied to audited terms, gives the second sentence of the corollary from the four
literature inputs of the chain. -/
theorem final (hMain : Moduli2.Main) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : Moduli2.Body :=
  hMain (OwnerModuliHyps.cofInFinal hF hk hf hs) (OwnerModuliHyps.apInFinal hs) AuditFundLemma.lower
    OwnerModuliHyps.dyadicIn OwnerModuliHyps.bandEst

end OwnerModuli2Hyps
