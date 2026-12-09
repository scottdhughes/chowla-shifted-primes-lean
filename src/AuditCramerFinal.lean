import AuditCR
import AuditCof2Final
import AuditMobFinal

/-!
Audit composition for Cramer. `AuditCR.n43 : Cramer.Main` is the module's target
(assembled from the constituent proof modules), with
`Cramer.Main := Cof2.Cof2Body → Mob.VThree → Cramer.CramerBody` (CramerDefs.lean 7453b8bf…).
Its two hypotheses are discharged by earlier audits:
* `Cof2.Cof2Body` by `AuditCof2Final.cof2BodyNoShiu` (Cofactor2, from FordZeta, KhaleZF, FordHurwitz,
 SWIK; no ShiuTau3), and, for comparison, by `AuditCof2Final.cof2Body` (the frozen form, which also takes ShiuTau3);
* `Mob.VThree` by `AuditMobFinal.vThree` (Mobius pin n84 applied to Mertens's `MertensV3.V3`,
 no hypothesis).
-/

namespace AuditCramerFinal

/-- Theorem thm:cramer as frozen (`Cramer.CramerBody`), modulo the four engine inputs of the chain. -/
theorem cramerBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Cramer.CramerBody :=
  AuditCR.n43 (AuditCof2Final.cof2BodyNoShiu hF hk hf hs) AuditMobFinal.vThree

/-- The same through the frozen `Cof2.Main` route, which also takes ShiuTau3. -/
theorem cramerBodyShiu (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) (hShiu : Cof.ShiuTau3) : Cramer.CramerBody :=
  AuditCR.n43 (AuditCof2Final.cof2Body hF hk hf hs hShiu) AuditMobFinal.vThree

end AuditCramerFinal
