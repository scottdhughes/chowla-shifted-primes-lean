import AuditWM
import AuditTruncFinal
import AuditMobFinal
import OwnerWPins
import OwnerDMob

/-!
Audit composition for WMob (WeightedDefs.lean a7017324…). `AuditWM.*` is assembled from the constituent proof modules:
* `AuditWM.n58 : Weighted.MainWMob = Trunc.Body1 → Trunc.BrunBody → Trunc.DCClass → Trunc.DCMoment → Mob.VThree →
 Weighted.WMobBody` (thm:weighted, the form of thm:mobius);
* `AuditWM.n59 : Weighted.MainDMob = Weighted.WMobBody → Weighted.DivMobBody` (thm:divisor, the same form);
* pins `AuditWM.n60 : Weighted.WGenMob`, `AuditWM.n63 : Weighted.DivGenMob`.
The five hypotheses of the first target are discharged by earlier audits:
* `Trunc.Body1`, `Trunc.BrunBody`, `Trunc.DCClass`, `Trunc.DCMoment` by `AuditTruncFinal` (Trunc);
* `Mob.VThree` by `AuditMobFinal.vThree` (Mobius pin applied to Mertens; no hypothesis).
What stays a hypothesis: the four literature inputs of thm:engine and `Trunc.Pollack11` (Pollack, Glasgow Math. J.
62 (2020), Theorem 1.1). No Shiu input.
-/

namespace AuditWMobFinal

/-- thm:weighted, the form of thm:mobius, as frozen, from the five literature inputs. -/
theorem wMobBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Weighted.WMobBody :=
  AuditWM.n58 (AuditTruncFinal.body1 hF hk hf hs) (AuditTruncFinal.brunBody hP) AuditTruncFinal.dcClass
    AuditTruncFinal.dcMoment AuditMobFinal.vThree

/-- thm:divisor, the form of thm:mobius, as frozen, from the same five inputs. -/
theorem divMobBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Weighted.DivMobBody :=
  AuditWM.n59 (wMobBody hF hk hf hs hP)

/-- The stage's pins. -/
theorem wGenMob : Weighted.WGenMob := AuditWM.n60

theorem divGenMob : Weighted.DivGenMob := AuditWM.n63

/-- Round trips: `F = 1`, `δ = 1` and `C = 1` give back thm:mobius, here with Pollack in place of Shiu. -/
theorem mobBodyBackW (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Mob.MobBody :=
  wGenMob (wMobBody hF hk hf hs hP)

theorem mobBodyBackD (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Mob.MobBody :=
  divGenMob (divMobBody hF hk hf hs hP)

/-- Cross-checks with the top-level audit's own proofs of the same frozen statements (written before the module's). -/
theorem divMobBodyOwner (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Weighted.DivMobBody :=
  OwnerDMob.mainDMob' (wMobBody hF hk hf hs hP)

theorem mobBodyBackOwner (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hP : Trunc.Pollack11) : Mob.MobBody :=
  OwnerWPins.pins.1 (wMobBody hF hk hf hs hP)

end AuditWMobFinal
