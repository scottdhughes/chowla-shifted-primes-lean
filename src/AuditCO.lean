import AffineProgression984
import BandShiu967
import ClassError984
import ClassMain984
import Coefficients981
import CofAvEq954
import CofBridgeAvEq954R2
import CofBridgeBandsOf954R2
import CofBridgeVbOf954R2
import CofLive954
import CofMobLiouville954
import CofMobMu954
import CofPart954
import CofRZRough954
import CofRoot962
import CofRough954
import CofSigMul954
import CofSigNorm954
import CofTarget962
import CofTauBound954
import CofTauMult954
import CofTauPow954
import CofUnique954
import CorePinsProof
import Correction380
import CorrectionBoundProof
import CutOff975
import F982Arith
import F982Sum
import F993Root
import FE983
import FactorialProof
import FbTau958
import FirstProof
import HigherMoments981
import Holder981
import Legendre380
import N20Main
import Pins981
import PlanPins958
import PrimeBounds958
import RC983
import ReduceBundled958
import Regroup984
import Root382
import Root991
import RoughIdentity958
import Split958
import SummatoryTau981
import Trunc986
import VrFactor990
import VsumPinsProof

/-!
Outside audit of Cofactor. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditCO

theorem n38 : MertensV3.CorePins := MertensV3.corePins
theorem n40 : MertensV3.FactorialBounds := MertensV3.factorialBounds_of n38
theorem n41 : MertensV3.CorrectionPins := MertensV3.correctionPins_of n38
theorem n42 : MertensV3.LegendreComparison := MertensV3.legendreComparison_of n41
theorem n43 : MertensV3.CorrectionBound := MertensV3.correctionBound_of n41
theorem n39 : MertensV3.First := MertensV3.first_of n40 n42 n43
theorem n37 : Band.VsumPins := Band.vsumPins
theorem n44 : MertensV3.PartialSummation := MertensV3.Transfer.partialSummation n38 n37
theorem n70 : CofPlan.PrimeBounds := PrimeBounds958.primeBounds n39 n44
theorem n72 : CofPlan.FbTau := FbTau958.fbTau
theorem n48 : CofBridge.BandsOf := CofBridgeBandsOf954R2.main
theorem n75 : CofPlan.Reduce := ReduceBundled958.reduce n70 n72 n48
theorem n76 : CofPlan.RoughIdentity := RoughIdentity958.roughIdentity
theorem n62 : CofPins.SRPart := CofPart954.srPart
theorem n90 : CofPins.SRRough := CofRough954.srRough n62
theorem n93 : CofPins.RZRough := CofRZRough954.rzRough n90
theorem n80 : CofPlan.Split := Split958.split n76 n62 n93
theorem n113 : CofTypeI959.SummatoryTau := Gate981Tau.summatory_tau
theorem n116 : CofTypeI959.HigherMoments := Gate981Mom.higher_moments
theorem n92 : CofPins.SRUnique := CofUnique954.srUnique
theorem n117 : CofTypeI959.Coefficients := Gate981Coef.coefficients n62 n90 n92
theorem n138 : CofTypeITrunc959.FiniteError := Audit983FE.finiteError
theorem n125 : CofTypeITrunc959.HolderFourth := Gate981Holder.holder_fourth
theorem n140 : CofTypeI959.Truncation := Trunc986.truncation n138 n125
theorem n145 : CofTypeI959.ResidueClasses := Audit983.residueClasses
theorem n147 : CofTypeI959.AffineProgression := CofAffine984.main
theorem n160 : CofTypeI959.VrFactor := VrProof990.vrFactor n62 n90 n92
theorem n130 : CofTypeIAssembly972.Regroup := CofRegroup984.main
theorem n131 : CofTypeIAssembly972.ClassError := CofClassErrorFinal984.main
theorem n133 : CofTypeIAssembly972.ClassMain := CofClassMain984.main
theorem n49 : CofBridge.VbOf := CofBridgeVbOf954R2.main
theorem n109 : CofPins.SigNorm := CofSigNorm954.sigNorm
theorem n81 : CofPlan.TypeITerm := F993Root.typeI_direct n70 n72 n113 n116 n117 n140 n145 n147 n160 n130 n131 n133 n48 n49 n109
theorem n122 : CofTII.SmoothMultiplier := F982Arith.smoothMultiplier
theorem n139 : CofTII.TailSum := F982Sum.tailSum
theorem n85 : CofPlan.BandShiu := CofBandShiu967.bandShiu n70 n39
theorem n110 : CofPlan.CutOff := CofCutOff975.cutoff_of n85
theorem n87 : CofPlan.TypeIITerm := Root991.typeIITerm n122 n139 n110 n85 n76
theorem n89 : CofPlan.Root := CofRoot962.root_of n75 n80 n81 n87
theorem n36 : Cof.Main := CofTarget962.main_of n89 n75 n80 n81 n87
theorem n57 : CofPins.Live := CofLive954.live
theorem n59 : CofPins.MobMu := CofMobMu954.mobMu n62
theorem n60 : CofPins.MobLiouville := CofMobLiouville954.mobLiouville n62
theorem n64 : CofPins.SigMul := CofSigMul954.sigMul
theorem n65 : CofPins.AvEq := CofAvEq954.avEq
theorem n84 : CofPins.Tau3Pow := CofTauPow954.tau3Pow
theorem n86 : CofPins.Tau3Mult := CofTauMult954.tau3Mult
theorem n88 : CofPins.Tau3Bound := CofTauBound954.tau3Bound
theorem n91 : CofPlan.PlanPins := PlanPins958.planPins
theorem n112 : CofTypeIShared972.Pins := Gate981Pins.pins
theorem n47 : CofBridge.AvEq := CofBridgeAvEq954R2.main
theorem n45 : MertensV3.V3 := MertensV3.root382 n39 n44

end AuditCO
