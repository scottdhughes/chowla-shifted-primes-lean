import ModuliRoot
import ModuliDimension1506
import ModuliSieveProof
import ModuliModel1506
import OneScaleDraft
import CoveringF1510
import OwnerModuliPins
import OwnerModuliHyps

/-! Audit of Moduli: ONE term for the target from the recorded files, and its composition with
the kernel-checked hypotheses. -/

namespace AuditModuli

/-- The stage's target, with no hypothesis beyond the five written in it. -/
theorem main : Moduli.Main :=
  ModuliPlanRoot.main ModuliDimension1506.main ModuliSieveProof.sieve ModuliModel1506.main
    OneScaleDraft.oneScale CoveringF1510.covering

theorem goodPin : Moduli.GoodPin := OwnerModuliPins.goodPin
theorem excPin : Moduli.ExcPin := OwnerModuliPins.excPin

/-- Corollary cor:moduli, first claim, from the four literature inputs of the chain. -/
theorem moduliBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Moduli.ModuliBody :=
  OwnerModuliHyps.final main hF hk hf hs

end AuditModuli
