import Moduli2PlanRoot
import Moduli2OneTuple1523
import TupleSumGate1526
import Moduli2PrimePairs1524
import Moduli2LargeCount1527
import PlanPinGate1525
import OwnerModuli2Pins
import OwnerModuli2Hyps

/-! Audit of Moduli2: ONE term for the target from the recorded files, and its composition with
the kernel-checked hypotheses. -/

namespace AuditModuli2

/-- The stage's target, with no hypothesis beyond the five written in it. -/
theorem main : Moduli2.Main :=
  Moduli2PlanRoot.main Moduli2OneTuple1523.main TupleSumGate1526.tupleSum Moduli2PrimePairs1524.main
    Moduli2LargeCount1527.largeCount

theorem factorPin : Moduli2.FactorPin := OwnerModuli2Pins.factorPin
theorem goodPin : Moduli2.GoodPin := OwnerModuli2Pins.goodPin
theorem planPin : Moduli2Plan.PlanPin := PlanPinGate1525.planPin

/-- Corollary cor:moduli, second sentence, from the four literature inputs of the chain. -/
theorem body (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Moduli2.Body :=
  OwnerModuli2Hyps.final main hF hk hf hs

end AuditModuli2
