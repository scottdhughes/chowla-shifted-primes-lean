import AuditTR
import AuditNoShiuFinal
import AuditCof2Final

/-!
Audit composition for Trunc (TruncDefs.lean a9b29db5…). `AuditTR.*` is assembled from the constituent proof modules:
* `AuditTR.n36 : Trunc.Main1 = Cof.CofBody → Trunc.Body1` (lem:trunc, first display);
* `AuditTR.n39 : Trunc.Main2 = Cof2.Cof2Body → Trunc.Body2` (lem:trunc, second display);
* `AuditTR.n41 : Trunc.MainBrun = Trunc.Pollack11 → Trunc.BrunBody` (lem:brun);
* `AuditTR.n43 : Trunc.DCClass` (the growth claim of line 341), `AuditTR.n53 : Trunc.DCMoment`;
* pins `AuditTR.n46 : Trunc.TruncPins`, `AuditTR.n49 : Trunc.Gen1`, `AuditTR.n51 : Trunc.Gen2`.
The two cofactor hypotheses are discharged by earlier audits, with no Shiu input:
* `Cof.CofBody` by `AuditNoShiuFinal.cofBody` (NoShiu);
* `Cof2.Cof2Body` by `AuditCof2Final.cof2BodyNoShiu` (Cofactor2).
`Trunc.Pollack11` (Pollack, Glasgow Math. J. 62 (2020), Theorem 1.1) stays a hypothesis: it is the one new
literature input, and nothing here proves it.
-/

namespace AuditTruncFinal

/-- lem:trunc, first display, from the four literature inputs of thm:engine. -/
theorem body1 (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Trunc.Body1 :=
  AuditTR.n36 (AuditNoShiuFinal.cofBody hF hk hf hs)

/-- lem:trunc, second display, from the four literature inputs of thm:engine. -/
theorem body2 (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Trunc.Body2 :=
  AuditTR.n39 (AuditCof2Final.cof2BodyNoShiu hF hk hf hs)

/-- lem:brun, from Pollack's Theorem 1.1 alone. -/
theorem brunBody (hP : Trunc.Pollack11) : Trunc.BrunBody :=
  AuditTR.n41 hP

/-- The growth claim of line 341: no hypothesis. -/
theorem dcClass : Trunc.DCClass := AuditTR.n43

/-- `∑_{h ≤ M} d_C(h)² ≤ M (1 + log M)^{C² − 1}`: no hypothesis. -/
theorem dcMoment : Trunc.DCMoment := AuditTR.n53

/-- The pins of TruncDefs. -/
theorem truncPins : Trunc.TruncPins := AuditTR.n46

/-- `C = 1` in lem:trunc gives back the two bounds of (eq:cofactorg) exactly. -/
theorem gen1 : Trunc.Body1 → Cof.CofBody := AuditTR.n49

theorem gen2 : Trunc.Body2 → Cof2.Cof2Body := AuditTR.n51

/-- Round trips: the generalised bodies give back the audited ones. -/
theorem cofBodyBack (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Cof.CofBody := gen1 (body1 hF hk hf hs)

theorem cof2BodyBack (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Cof2.Cof2Body := gen2 (body2 hF hk hf hs)

end AuditTruncFinal
