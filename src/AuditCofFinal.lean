import AuditCO
import AuditEngineFinal
import AuditTypeIFinal
import AuditRoughFinal

/-!
Audit composition for Cofactor. `AuditCO.n36 : Cof.Main` is the module's root (generated
by assembly of the constituent proof modules). The five hypotheses of `Cof.Main` other than
`ShiuTau3` are discharged by the earlier audits:
* `AuditEngineFinal.engineBody` (Engine) and `AuditEngineFinal.vin` (V1, V3 of Mertens);
* `AuditTypeIFinal.typeIBody`, `AuditTypeIFinal.apBody` (TypeI, no hypothesis);
* `AuditRoughFinal.roughA` (Rough, from Khale and Ford).
`ShiuTau3` stays a named literature input (Shiu, Theorem 1, as in MSTT I, Lemma 2.17).
-/

namespace AuditCofFinal

/-- The first bound of (eq:cofactorg), modulo the four literature inputs of thm:engine and Shiu's bound. -/
theorem cofBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : Cof.CofBody :=
  AuditCO.n36 (AuditEngineFinal.engineBody hF hk hf hs) AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody
    (AuditRoughFinal.roughA hk hf) AuditEngineFinal.vin hShiu

end AuditCofFinal
