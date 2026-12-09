import AuditSqTwist
import AuditWCramFinal
import OwnerSqCram

/-!
# First step of the proof of cor:squares (line 412), from the literature inputs

The audited Cramér form of thm:weighted at `F = f = b`, with the density condition and the prime-sum bound for `b`
proved in SqTwist (audit term `AuditSqTwist`).
-/

namespace FinalSqCram

theorem sqCramBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK)
    (hp : Trunc.Pollack11) : OwnerSqCram.SqCramBody :=
  OwnerSqCram.sqCram (AuditWCramFinal.wCramBody hF hk hf hs hp) AuditSqTwist.densityBody AuditSqTwist.bSumBody

/-- `Sq.SWIK` is the chain's `ArcsMS.SWIK`. -/
theorem swik_iff : Sq.SWIK ↔ ArcsMS.SWIK := Iff.rfl

theorem bTwistBody (hs : ArcsMS.SWIK) : Sq.BTwistBody := AuditSqTwist.mainTwist hs
theorem psiBody (hs : ArcsMS.SWIK) : Sq.PsiBody := AuditSqTwist.mainPsi hs

end FinalSqCram
