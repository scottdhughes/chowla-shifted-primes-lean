import OwnerOmModelHyps
import OmTwist1599
import OmMarkedCof1600
import OmRoot1613
import OmMkModel1609
import OmMkMain1608
import OmTwGlue1604
import OmTwConv1604
import ConvSplit1603
import SigBand1598
import SmMom1432
import SqVrMain1431
import Psi1395
import Hyperbola1392
import Opus1387Mertens
import O1393Main
import DCF1247
import Amp1251
import Coeff1251
import WTwiceMain1248
import AmpBridgeClose1252
import BandProduct1030
import WCMarkedTerm1272
import WCCZLog1281
import OwnerSqModelPins

/-!
# Audit term for OmModel: the declarations named by the verified modules, composed with no plan
hypothesis left, for the three frozen targets and the three pins; then the consumer check.
-/

namespace AuditOmModel

-- route (A)
theorem psiNonprincipal : SqTwistPlan.PsiNonprincipal := T3Psi1395.main
theorem hyperbola : SqTwistPlan.Hyperbola := Sol1392.hyperbola
theorem mertensLam : SqTwistPlan.MertensLam := Opus1387M.mertensLam
theorem meanFromLam : SqTwistPlan.MeanFromLam := Opus1393.meanFromLam hyperbola mertensLam
theorem mainOmTwist : OmModel.MainOmTwist := OmTwist1599.main_of psiNonprincipal meanFromLam

-- route (B)
theorem dcFacts : WPlan.DCFacts := Sol1247DC.dcFacts
theorem ampW : WPlan.AmpW := Sol1251Amp.main dcFacts
theorem coeffBounds : WPlan.CoeffBounds := Sol1251Coeff.main dcFacts
theorem twiceDiv : WPlan.TwiceDiv := WProof1248.twiceDiv
theorem ampBridge : MobPlan.AmpBridge := Fable1252Amp.ampBridge
theorem bandProduct : MobPlan.BandProduct := BandPort1030.main
theorem markedTerm : WCPlan.MarkedTerm := WCMarkedTerm1272.markedTerm
theorem czLog : WCPlan.CZLog := WCCZLog1281.czLog
theorem mainMarkedCof : OmModel.MainMarkedCof :=
  OmMarkedCof1600.main_of markedTerm czLog dcFacts ampW coeffBounds twiceDiv ampBridge bandProduct

-- route (C)
theorem omTwistConv : OmPlan.OmTwistConv := OmTwConv1604.omTwistConv
theorem omConvSplit : OmPlan.OmConvSplit := ConvSplit1603.omConvSplit
theorem smoothMoment : SqPlan.SmoothMoment := SmMom1432.smooth_moment
theorem omTwistTransfer : OmPlan.OmTwistTransfer := OmTwGlue1604.transfer_of omTwistConv omConvSplit smoothMoment
theorem sigBand : OmPlan.SigBand := SigBand1598.sigBand
theorem vrClosed : SqPlan.VrClosed := SqVrMain1431.main
theorem omMarkedTwist : OmPlan.OmMarkedTwist := OmMarked1608.main omTwistTransfer vrClosed sigBand ampBridge
theorem omMarkedModel : OmPlan.OmMarkedModel := OmMarkedModel1609.main vrClosed omMarkedTwist ampBridge
theorem vwBounds : SqModel.VwBounds := OwnerSqModelPins.vwBounds
theorem zOmPin : OmModel.ZOmPin := OwnerOmModelPins.zOmPin
theorem zOmMultD : OmModel.ZOmMultD := OwnerOmModelPins.zOmMultD
theorem shiftPin : OmModel.ShiftPin := OwnerOmModelPins.shiftPin
theorem mainMarkedModel : OmModel.MainMarkedModel :=
  OmRoot1613.mainMarkedModel_of omMarkedModel ampBridge bandProduct vwBounds mainOmTwist zOmMultD shiftPin

-- the bodies from the literature inputs of the chain, and the consumer check
theorem omTwistBody (hs : ArcsMS.SWIK) : OmModel.OmTwistBody := OwnerOmModelHyps.omTwistBody mainOmTwist hs
theorem markedCofBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    OmModel.MarkedCofBody := OwnerOmModelHyps.markedCofBody mainMarkedCof hF hk hf hs
theorem markedModelBody (hs : ArcsMS.SWIK) : OmModel.MarkedModelBody :=
  OwnerOmModelHyps.markedModelBody mainMarkedModel hs
theorem combBody (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    OwnerOmCompare.CombBody := OwnerOmModelHyps.combBody mainMarkedCof mainMarkedModel hF hk hf hs

end AuditOmModel
