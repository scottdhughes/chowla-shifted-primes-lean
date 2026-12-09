import Amp1251
import AmpBridgeClose1252
import BandProduct1030
import Coeff1251
import DCF1247
import DensityBands1247
import DensityDC1247
import DensityTotal1247
import ExpDC1247
import MarkedSplitProof1031
import PinDivCram1274
import PinWCram1274
import Unmarked1251
import WCCZLog1281
import WCDivSharp1272
import WCMarkedBound1278
import WCMarkedTerm1272
import WCPrimePowers1272
import WCRange1272
import WCRootD1272
import WCRootW1272
import WCUnmarked1272
import WDyadic1248
import WTwiceMain1248

/-!
Outside audit of WCram. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditWC

theorem n53 : WCPlan.MarkedTerm := WCMarkedTerm1272.markedTerm
theorem n60 : WCPlan.CZLog := WCCZLog1281.czLog
theorem n62 : WPlan.DCFacts := Sol1247DC.dcFacts
theorem n64 : WPlan.AmpW := Sol1251Amp.main n62
theorem n65 : WPlan.CoeffBounds := Sol1251Coeff.main n62
theorem n72 : WPlan.TwiceDiv := WProof1248.twiceDiv
theorem n75 : MobPlan.AmpBridge := Fable1252Amp.ampBridge
theorem n76 : MobPlan.BandProduct := BandPort1030.main
theorem n54 : WCPlan.MarkedBound := WCMarkedBound1278.markedBound_of n53 n60 n62 n64 n65 n72 n75 n76
theorem n66 : WPlan.UnmarkedW := Sol1251Unmarked.main
theorem n73 : WPlan.DensityBands := Sol1247Bands.densityBands
theorem n77 : MobPlan.MarkedSplit := Opus1031Marked.markedSplit
theorem n56 : WCPlan.UnmarkedBound := WCUnmarked1272.unmarkedBound_of n66 n73 n75 n76 n77
theorem n67 : WPlan.DensityTotal := Sol1247Density.densityTotal
theorem n57 : WCPlan.RangeBound := WCRange1272.rangeBound_of n54 n56 n67
theorem n74 : WPlan.DyadicW := WProof1248.dyadicW
theorem n58 : WCPlan.PrimePowers := WCPrimePowers1272.primePowers
theorem n44 : Weighted.MainWCram := WCRootW1272.main_of n57 n74 n67 n62 n58 n60
theorem n68 : WPlan.DensityDC := Sol1247Density.densityDC
theorem n71 : WPlan.ExpDC := Sol1247Density.expDC
theorem n63 : WCPlan.DivSharp := WCDivSharp1272.divSharp n68 n71 n62
theorem n46 : Weighted.MainDCram := WCRootD1272.rootD n63
theorem n47 : Weighted.WGenCram := Fable1274WCram.wGenCram
theorem n48 : Weighted.DivGenCram := Fable1274DivCram.divGenCram

end AuditWC
