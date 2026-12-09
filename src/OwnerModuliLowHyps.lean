import ModuliLowDefs
import OwnerModuliLowChain
import OwnerBVBridge

/-!
Audit composition for ModuliLow: the five hypotheses of `ModuliLow.Main`, each from a statement that is
already kernel-checked, in ONE environment (the chain and the ported Bombieri-Vinogradov development together).
`final` is the whole composition with the module's target as a variable.
-/

namespace OwnerModuliLowHyps

/-- Corollary cor:modulilow from the module's target and the four literature inputs of the chain. The
Bombieri-Vinogradov theorem is NOT an input: it is proved (ported goldbach-lean entry). -/
theorem final (hMain : ModuliLow.Main) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : ModuliLow.Body :=
  hMain (OwnerModuliLowChain.lowInFinal hF hk hf hs) OwnerBVBridge.bvIn AuditFundLemma.lower
    OwnerModuliHyps.dyadicIn OwnerModuliHyps.bandEst

end OwnerModuliLowHyps
