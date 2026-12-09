import SqRoot1424
import SqMarkedRange1437
import SqMarkedModel1437
import SqMarkedMain1434
import BTwGlue1432
import TwConv1432
import SmMom1432
import SqConvMain1436
import SqVrMain1431
import SqUnmarkedMain1434
import OwnerSqModelPins
import WCUnmarked1272
import Unmarked1251
import DensityBands1247
import AmpBridgeClose1252
import BandProduct1030
import MarkedSplitProof1031
import WDyadic1248

/-!
Audit of SqModel: ONE term for `SqModel.MainSqModel`, built from the proof files of the
stage's record (latest verified proof of each node, files taken by hash from the evidence store) and from pack proofs
of earlier audited stages. No hypothesis beyond the thirteen in the frozen statement.
-/

namespace AuditSqModel

theorem vrClosed : SqPlan.VrClosed := SqVrMain1431.main

theorem transfer : SqPlan.BTwistTransfer :=
  BTwGlue1432.transfer_of TwConv1432.twist_conv SqConv1436.main SmMom1432.smooth_moment

theorem markedTwist : SqPlan.MarkedTwist := SqMarked1434.main transfer vrClosed

theorem markedModel : SqPlan.MarkedModel :=
  SqMarkedModel1437.markedModel_of vrClosed markedTwist Fable1252Amp.ampBridge

theorem markedRange : SqPlan.MarkedRange :=
  SqMarkedRange1437.markedRange_of markedModel Fable1252Amp.ampBridge BandPort1030.main OwnerSqModelPins.vwBounds

theorem unmarkedModel : SqPlan.UnmarkedModel :=
  SqUnmarked1434.main Sol1251Unmarked.main Sol1247Bands.densityBands OwnerSqModelPins.vwFactor

theorem unmarkedBound : WCPlan.UnmarkedBound :=
  WCUnmarked1272.unmarkedBound_of Sol1251Unmarked.main Sol1247Bands.densityBands Fable1252Amp.ampBridge
    BandPort1030.main Opus1031Marked.markedSplit

/-- The counted target of SqModel. -/
theorem mainSqModel : SqModel.MainSqModel :=
  SqRoot1424.root markedRange unmarkedModel unmarkedBound WProof1248.dyadicW OwnerSqModelPins.vwBounds

theorem vwVals : SqModel.VwVals := OwnerSqModelPins.vwVals

end AuditSqModel
