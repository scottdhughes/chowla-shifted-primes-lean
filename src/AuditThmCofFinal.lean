import AuditTC
import AuditCofFinal
import AuditCof2Final

/-!
Audit composition for ThmCof (ThmCofDefs.lean db21fa39…). The four targets, assembled from the constituent proof modules:
* `AuditTC.n39 : ThmCof.Main1 := Cof.CofBody → Body1`;
* `AuditTC.n41 : ThmCof.Main2 := Cof2.Cof2Body → Body2`;
* `AuditTC.n44 : ThmCof.MainLow := Body1 → Body2 → Low1Body ∧ Low2Body`;
* `AuditTC.n47 : ThmCof.MainStd := Low1Body → Low2Body → Std1Body ∧ Std2Body`.
The two hypotheses are discharged by earlier audits:
* `Cof.CofBody` by `AuditCofFinal.cofBody` (Cofactor, from FordZeta, KhaleZF, FordHurwitz, SWIK and
 ShiuTau3; no Shiu-free route to the first bound is audited);
* `Cof2.Cof2Body` by `AuditCof2Final.cof2BodyNoShiu` (Cofactor2, the four engine inputs only).
ShiuTau3 enters through the first display only, but `MainLow` takes both bodies, so the conjunctions below carry it.
-/

namespace AuditThmCofFinal

/-- The first display of thm:cofactor in the generality of `Cof.CofBody`. -/
theorem body1 (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : ThmCof.Body1 :=
  AuditTC.n39 (AuditCofFinal.cofBody hF hk hf hs hShiu)

/-- The second display of thm:cofactor in the generality of `Cof2.Cof2Body`, without Shiu's bound. -/
theorem body2 (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    ThmCof.Body2 :=
  AuditTC.n41 (AuditCof2Final.cof2BodyNoShiu hF hk hf hs)

/-- Theorem thm:low as frozen (every start), modulo the four engine inputs and Shiu's bound. -/
theorem low (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : ThmCof.Low1Body ∧ ThmCof.Low2Body :=
  AuditTC.n44 (body1 hF hk hf hs hShiu) (body2 hF hk hf hs)

/-- Theorem thm:cofactor as frozen (the standard start), modulo the four engine inputs and Shiu's bound. -/
theorem std (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hShiu : Cof.ShiuTau3) : ThmCof.Std1Body ∧ ThmCof.Std2Body :=
  AuditTC.n47 (low hF hk hf hs hShiu).1 (low hF hk hf hs hShiu).2

end AuditThmCofFinal
