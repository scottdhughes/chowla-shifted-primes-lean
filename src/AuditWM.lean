import Amp1251
import AmpBridgeClose1252
import BandProduct1030
import Coeff1251
import DCF1247
import DensityBands1247
import DensityDC1247
import DensityTotal1247
import ExpDC1247
import FormsLocal1019
import MarkedSplitProof1031
import PinDivGen1235
import PinWGen1235
import Unmarked1251
import WDivSharp1234
import WDyadic1248
import WMainD1234
import WMarked1249
import WRootWMain1234
import WTwiceMain1248

/-!
Outside audit of WMob. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditWM

theorem n77 : WPlan.DCFacts := Sol1247DC.dcFacts
theorem n79 : WPlan.AmpW := Sol1251Amp.main n77
theorem n80 : WPlan.CoeffBounds := Sol1251Coeff.main n77
theorem n84 : WPlan.MarkedTermW := WMarked1249.main
theorem n81 : WPlan.TwiceDiv := WProof1248.twiceDiv
theorem n83 : WPlan.UnmarkedW := Sol1251Unmarked.main
theorem n85 : WPlan.DensityBands := Sol1247Bands.densityBands
theorem n88 : WPlan.DensityTotal := Sol1247Density.densityTotal
theorem n90 : WPlan.DyadicW := WProof1248.dyadicW
theorem n101 : MobPlan.AmpBridge := Fable1252Amp.ampBridge
theorem n102 : MobPlan.FormsReduction := MobProbe1019.formsReduction
theorem n103 : MobPlan.BandProduct := BandPort1030.main
theorem n104 : MobPlan.MarkedSplit := Opus1031Marked.markedSplit
theorem n58 : Weighted.MainWMob := WRootW1234.rootW n77 n79 n80 n84 n81 n83 n85 n88 n90 n101 n102 n103 n104
theorem n93 : WPlan.DensityDC := Sol1247Density.densityDC
theorem n96 : WPlan.ExpDC := Sol1247Density.expDC
theorem n99 : WPlan.DivSharp := WDivSharp1234.divSharp n93 n96 n77
theorem n59 : Weighted.MainDMob := WMainD1234.rootD n99
theorem n60 : Weighted.WGenMob := Fable1235WGen.wGenMob
theorem n63 : Weighted.DivGenMob := Fable1235Div.divGenMob

end AuditWM
