import AuditMO
import AuditCofFinal
import AuditMertensFinal

/-!
Audit composition for Mobius. `AuditMO.n51 : Mob.Main` and `AuditMO.n52 : Mob.MainChowla`
are the module's targets (assembled from the constituent proof modules). Their two
hypotheses are discharged by earlier audits:
* `Cof.CofBody` by `AuditCofFinal.cofBody` (Cofactor, from FordZeta, KhaleZF, FordHurwitz, SWIK, ShiuTau3);
* `Mob.VThree` by the module's pin n84 (`MobPins.VThreeV3 : MertensV3.V3 ↔ VsumPins ∧ CorePins ∧ Mob.VThree`)
 applied to `AuditMertensFinal.v3` (Mertens, no hypothesis).
-/

namespace AuditMobFinal

theorem vThree : Mob.VThree := (Iff.mp AuditMO.n84 AuditMertensFinal.v3).2.2

/-- Theorem thm:mobius as frozen (`Mob.MobBody`), modulo the five literature inputs of the chain. -/
theorem mobBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Mob.MobBody :=
  AuditMO.n51 (AuditCofFinal.cofBody hF hk hf hs hShiu) vThree

/-- Theorem thm:chowla as frozen (`Mob.ChowBody`), modulo the same five inputs. -/
theorem chowBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Mob.ChowBody :=
  AuditMO.n52 (AuditCofFinal.cofBody hF hk hf hs hShiu) vThree

end AuditMobFinal
