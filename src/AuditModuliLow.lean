import ModuliLowPlanRoot
import SieveL1543
import ModuliLowModel1539
import ModuliLowCount1540
import ModuliLowCover1538
import OwnerModuliLowPins
import PinCheck1531
import OwnerModuliLowHyps

/-!
Audit of ModuliLow: ONE term for the module's target from the recorded proved modules, and its
composition with the already kernel-checked hypotheses (the chain's four literature inputs remain; Bombieri-Vinogradov
is proved in the ported development).
-/

namespace AuditModuliLow

theorem main : ModuliLow.Main :=
  ModuliLowPlanRoot.main SieveL1543.sieveL ModuliLowModel1539.model ModuliLowCount1540.count ModuliLowCover1538.cover

theorem piPin : BV.PiPin := OwnerModuliLowPins.piPin
theorem cntPin : ModuliLow.CntPin := OwnerModuliLowPins.cntPin
theorem excPin : ModuliLow.ExcPin := OwnerModuliLowPins.excPin
theorem planPin : ModuliLowPlan.PlanPinL := PinCheck1531.pin

/-- Corollary cor:modulilow from the four literature inputs of the chain. -/
theorem body (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ModuliLow.Body := OwnerModuliLowHyps.final main hF hk hf hs

/-- The corollary, unfolded once (the statement the kernel checked, as text). -/
theorem body_text (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ∀ A : ℝ, 0 < A → ∃ Cs : ℝ, ∀ b : ℤ, b ≠ 0 → ∃ C H0 : ℝ, ∀ H : ℝ, H0 ≤ H →
      ((ModuliLow.exc b Cs H).card : ℝ) ≤ C * H * Real.log H ^ (-A) := body hF hk hf hs

end AuditModuliLow
