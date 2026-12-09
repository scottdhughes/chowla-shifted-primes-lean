import OwnerSqModel
import FinalSqCram
import AuditSqTwist
import AuditTypeIFinal
import AuditEngineFinal
import AuditTruncFinal
import AuditMobFinal
import AuditC2

/-!
# Audit check: every hypothesis of `SqModel.MainSqModel` is an audited term of this project, so the target gives
`Pollack11 → SWIK → SqModelBody`, and with `FinalSqCram.sqCramBody` the corollary step (eq:squaresmodel).
-/

namespace OwnerSqModelHyps

theorem sqModelBody (h : SqModel.MainSqModel) (hs : ArcsMS.SWIK) (hp : Trunc.Pollack11) : SqModel.SqModelBody :=
  h AuditTypeIFinal.typeIBody AuditTypeIFinal.apBody AuditEngineFinal.vin AuditC2.n49 AuditC2.n62 AuditC2.n54
    (AuditTruncFinal.brunBody hp) AuditTruncFinal.dcClass AuditTruncFinal.dcMoment AuditMobFinal.vThree
    (AuditSqTwist.mainTwist hs) AuditSqTwist.densityBody AuditSqTwist.bSumBody

/-- (eq:squaresmodel) with `w = L^B`, from the five literature inputs, given the target. -/
theorem sqCorBody (h : SqModel.MainSqModel) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) (hp : Trunc.Pollack11) : OwnerSqModel.SqCorBody :=
  OwnerSqModel.sqCor (FinalSqCram.sqCramBody hF hk hf hs hp) (sqModelBody h hs hp)

end OwnerSqModelHyps
