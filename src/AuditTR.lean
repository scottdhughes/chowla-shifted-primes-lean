import CZExp1218
import CZLog1218
import RecipAbs1218
import TruncArithPf1211
import TruncBandSumPf1211
import TruncBrunCall1221
import TruncBrunLambda1221
import TruncBrunLw1221
import TruncBrunPP1221
import TruncBrunRoot1221
import TruncDCClassPf1211
import TruncDCMomentPf1211
import TruncDiv2Pf1211
import TruncDivBoundPf1211
import TruncMainOne1220
import TruncMainTwo1220
import TruncPinsPf1211
import TruncPlanPinsPf1211
import TruncSplitPf1211
import TruncSqLePf1211
import TruncStep4Pf1211
import TruncTail1220
import TruncTauLePowPf1211

/-!
Outside audit of Trunc. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditTR

theorem n60 : TruncPlan.FbSplit := TruncStep4Pf1211.fbSplit
theorem n62 : TruncPlan.SigScale := TruncStep4Pf1211.sigScale
theorem n65 : TruncPlan.Split := TruncSplitPf1211.split n60 n62
theorem n42 : TruncPlan.SqLe := TruncSqLePf1211.sqLe
theorem n53 : Trunc.DCMoment := TruncDCMomentPf1211.dcMoment n42
theorem n52 : TruncPlan.BandSum := TruncBandSumPf1211.bandSum
theorem n67 : TruncPlan.Tail := TruncTail1220.tail n53 n52
theorem n37 : TruncPlan.PlanPins := TruncPlanPinsPf1211.planPins
theorem n36 : Trunc.Main1 := TruncMainOne1220.main n65 n67 n37
theorem n54 : TruncPlan.RecipAbs := Opus1218S2.recipAbs
theorem n57 : TruncPlan.CZExp := Opus1218S2.czExp
theorem n58 : TruncPlan.CZLog := Opus1218S2.czLog_of n54 n57
theorem n39 : Trunc.Main2 := TruncMainTwo1220.main n65 n67 n37 n58
theorem n69 : TruncPlan.BrunCall := TruncBrunCallPf1221.brunCall n54
theorem n71 : TruncPlan.BrunPP := TruncBrunPPPf1221.brunPP
theorem n72 : TruncPlan.BrunLambda := TruncBrunLambdaPf1221.brunLambda n69 n54 n71
theorem n78 : TruncPlan.BrunLw := TruncBrunLwPf1221.brunLw n69 n57
theorem n41 : Trunc.MainBrun := TruncBrunPf1221.mainBrun n69 n72 n78
theorem n40 : TruncPlan.PrimePow := TruncArithPf1211.primePow
theorem n44 : TruncPlan.TauLePow := TruncTauLePowPf1211.tauLePow
theorem n48 : TruncPlan.Div2 := TruncDiv2Pf1211.div2
theorem n50 : TruncPlan.DivBound := TruncDivBoundPf1211.divBound n44 n48
theorem n43 : Trunc.DCClass := TruncDCClassPf1211.dcClass n40 n50
theorem n46 : Trunc.TruncPins := TruncPinsPf1211.truncPins
theorem n49 : Trunc.Gen1 := TruncPinsPf1211.gen1
theorem n51 : Trunc.Gen2 := TruncPinsPf1211.gen2

end AuditTR
