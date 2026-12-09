import AuditWC
import AuditTruncFinal
import AuditMobFinal
import OwnerWPins
import OwnerDCram

/-!
Audit composition for WCram (WeightedDefs.lean a7017324…). `AuditWC.*` is assembled from the constituent proof modules:
* `AuditWC.n44 : Weighted.MainWCram = Trunc.Body2 → Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree →
 Weighted.WCramBody` (thm:weighted, the form of thm:cramer);
* `AuditWC.n46 : Weighted.MainDCram = Weighted.WCramBody → Weighted.DivCramBody` (thm:divisor, the same form);
* pins `AuditWC.n47 : Weighted.WGenCram`, `AuditWC.n48 : Weighted.DivGenCram`.
The five hypotheses of the first target are discharged by earlier audits:
* `Trunc.Body2`, `Trunc.BrunBody`, `Trunc.DCClass`, `Trunc.DCMoment` by `AuditTruncFinal` (Trunc);
* `Mob.VThree` by `AuditMobFinal.vThree` (Mobius pin applied to Mertens; no hypothesis).
What stays a hypothesis: the four literature inputs of thm:engine and `Trunc.Pollack11` (Pollack, Glasgow Math. J.
62 (2020), Theorem 1.1). No Shiu input.
-/

namespace AuditWCramFinal

/-- thm:weighted, the form of thm:cramer, as frozen, from the five literature inputs. -/
theorem wCramBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Weighted.WCramBody :=
  AuditWC.n44 (AuditTruncFinal.body2 hF hk hf hs) (AuditTruncFinal.brunBody hP) AuditTruncFinal.dcClass
    AuditTruncFinal.dcMoment AuditMobFinal.vThree

/-- thm:divisor, the form of thm:cramer, as frozen, from the same five inputs. -/
theorem divCramBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Weighted.DivCramBody :=
  AuditWC.n46 (wCramBody hF hk hf hs hP)

/-- The stage's pins. -/
theorem wGenCram : Weighted.WGenCram := AuditWC.n47

theorem divGenCram : Weighted.DivGenCram := AuditWC.n48

/-- Round trips: `F = 1`, `δ = 1` and `C = 1` give back thm:cramer, here with Pollack in place of Shiu. -/
theorem cramerBodyBackW (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Cramer.CramerBody :=
  wGenCram (wCramBody hF hk hf hs hP)

theorem cramerBodyBackD (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Cramer.CramerBody :=
  divGenCram (divCramBody hF hk hf hs hP)

/-- Cross-checks with the top-level audit's own proofs of the same frozen statements (written before the module's and). -/
theorem divCramBodyOwner (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Weighted.DivCramBody :=
  OwnerDCram.mainDCram' (wCramBody hF hk hf hs hP)

theorem cramerBodyBackOwnerW (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Cramer.CramerBody :=
  OwnerWPins.pins.2.1 (wCramBody hF hk hf hs hP)

theorem cramerBodyBackOwnerD (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Cramer.CramerBody :=
  OwnerWPins.pins.2.2.2 (divCramBody hF hk hf hs hP)

end AuditWCramFinal
