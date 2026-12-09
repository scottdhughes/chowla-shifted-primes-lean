import AmpPartIProof
import AmpPinsProof
import AmpResults243
import BandProduct1030
import CorePinsProof
import Correction380
import CorrectionBoundProof
import CramerLiveLocal
import CramerParamsLocal
import CramerPrimePowersLocal
import CramerRootMain
import CramerRootRange
import CramerWRangeProof1131
import CzLogDraft
import DyadicSumProof1031
import FactorialProof
import FirstProof
import JointInstances1145
import JointSieve1145
import Legendre380
import MarkedBoundDraft
import MarkedSplitProof1031
import MarkedTermDraft
import MobBridge1017
import MobDefsPins1034
import N20Main
import PinGate1127Defs
import PinGate1127LeftTen
import PinGate1127Lw21
import PinGate1127Lw35
import PinGate1127Lw36
import PinGate1127OddMultD
import PinGate1127OddSums
import RegisterCof2Defs1127
import RegisterCofDefs1116
import RegisterCountDefs1116
import RegisterCramerDefs1127
import RegisterDirtyDefs1116
import RegisterDirtyGen1116
import RegisterEngAsmDefs1116
import RegisterEngineB1116
import RegisterEngineDefs1116
import RegisterEngineH1116
import RegisterHeadDefs1116
import RegisterHeadTargets1116
import RegisterMobDefs1127
import RegisterMsDefs1116
import RegisterMsTargets1116
import RegisterMvDefs1116
import RegisterMvTargets1116
import RegisterRegDefs1116
import RegisterRootA1116
import RegisterRootDefs1116
import RegisterRootTargets4611116
import RegisterRootZ1116
import RegisterRoughDefs1116
import RegisterTypeIDefs1116
import RegisterVsumDefs1116
import RegisterZsDefs1116
import RegisterZsTargets1116
import SelbergPackBridge
import SelbergPackPins
import UnmarkedBoundDraft
import VsumPinsProof

/-!
Outside audit of Cramer. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditCR

theorem n1 : True := CramerRegistration1116.registerRegDefs
theorem n2 : True := CramerRegistration1116.registerCountDefs
theorem n3 : True := CramerRegistration1116.registerDirtyGen
theorem n4 : True := CramerRegistration1116.registerDirtyDefs
theorem n5 : True := CramerRegistration1116.registerEngineDefs
theorem n6 : True := CramerRegistration1116.registerRootDefs
theorem n8 : True := CramerRegistration1116.registerEngineB
theorem n9 : True := CramerRegistration1116.registerRootTargets461
theorem n11 : True := CramerRegistration1116.registerRootZ
theorem n12 : True := CramerRegistration1116.registerRootA
theorem n13 : True := CramerRegistration1116.registerEngineH
theorem n18 : True := CramerRegistration1116.registerHeadDefs
theorem n20 : True := CramerRegistration1116.registerHeadTargets
theorem n21 : True := CramerRegistration1116.registerMsDefs
theorem n22 : True := CramerRegistration1116.registerMsTargets
theorem n23 : True := CramerRegistration1116.registerMvDefs
theorem n24 : True := CramerRegistration1116.registerMvTargets
theorem n25 : True := CramerRegistration1116.registerZsDefs
theorem n26 : True := CramerRegistration1116.registerZsTargets
theorem n28 : True := CramerRegistration1116.registerEngAsmDefs
theorem n29 : True := CramerRegistration1116.registerTypeIDefs
theorem n30 : True := CramerRegistration1116.registerRoughDefs
theorem n32 : True := CramerRegistration1116.registerCofDefs
theorem n33 : True := CramerRegistration1127.registerCof2Defs
theorem n34 : True := CramerRegistration1116.registerVsumDefs
theorem n35 : True := CramerRegistration1127.registerMobDefs
theorem n36 : True := CramerRegistration1127.registerCramerDefs
theorem n41 : CramerPins.Lw21 := PinGate1127Lw21.lw21
theorem n86 : MobPlan.DefsPins := MobPins1034.main
theorem n97 : CramerPlan.MarkedTerm := MarkedTermDraft.markedTerm_of n86
theorem n79 : Amp.PartI := Amp.partI_proof
theorem n104 : Amp.PartII := Amp.partII243
theorem n105 : Amp.PartIII := Amp.partIII243
theorem n87 : MobPlan.AmpBridge := MobProbe1017.ampBridge_from_pack n79 n104 n105
theorem n114 : MobPlan.MarkedSplit := Opus1031Marked.markedSplit
theorem n111 : MobPlan.BandProduct := BandPort1030.main
theorem n65 : MertensV3.CorePins := MertensV3.corePins
theorem n67 : MertensV3.FactorialBounds := MertensV3.factorialBounds_of n65
theorem n68 : MertensV3.CorrectionPins := MertensV3.correctionPins_of n65
theorem n69 : MertensV3.LegendreComparison := MertensV3.legendreComparison_of n68
theorem n70 : MertensV3.CorrectionBound := MertensV3.correctionBound_of n68
theorem n66 : MertensV3.First := MertensV3.first_of n67 n69 n70
theorem n74 : Band.VsumPins := Band.vsumPins
theorem n71 : MertensV3.PartialSummation := MertensV3.Transfer.partialSummation n65 n74
theorem n90 : CramerPlan.CzLog := CzLogDraft.czLog_of n66 n71
theorem n115 : CramerPlan.MarkedBound := MarkedBoundDraft.markedBound_of n97 n87 n114 n111 n90
theorem n107 : SelbergPack.FundamentalTheoremSimple := SelbergPackBridge.fundamental
theorem n92 : CramerPlan.JointSieve := JointSieve1145.jointSieve n107
theorem n94 : CramerPlan.JointSieveA := JointInstances1145.jointA n86 n66 n90 n92
theorem n96 : CramerPlan.JointSieveB := JointInstances1145.jointB n86 n66 n90 n92
theorem n88 : CramerPlan.PrimePowers := CramerPrimePowersLocal.primePowers
theorem n116 : CramerPlan.UnmarkedBound := UnmarkedBoundDraft.unmarkedBound_of n94 n96 n114 n111 n88
theorem n89 : CramerPlan.Params := CramerParamsLocal.params
theorem n117 : CramerPlan.RangeBound := CramerRootRange.rangeBound_of n115 n116 n89
theorem n113 : MobPlan.DyadicSum := Opus1031Dyadic.dyadicSum
theorem n43 : Cramer.Main := CramerRoot.main_of n117 n113 n88 n90
theorem n46 : CramerPins.Lw35 := PinGate1127Lw35.lw35
theorem n47 : CramerNonvacuity1116.WRange := CramerWRangeProof1131.wRange
theorem n49 : CramerPins.Lw36 := PinGate1127Lw36.lw36
theorem n51 : CramerPins.LeftTen := PinGate1127LeftTen.leftTen
theorem n52 : CramerPins.OddMultD := PinGate1127OddMultD.oddMultD
theorem n54 : CramerPins.OddSums := PinGate1127OddSums.oddSums
theorem n56 : CramerPins.DefsPins := PinGate1127Defs.defsPins
theorem n76 : Amp.DefsPins := Amp.defsPins_proof
theorem n80 : SelbergPack.DefsPins := SelbergPackPins.pins
theorem n100 : CramerPlan.Live := CramerLiveLocal.live n86
theorem n108 : SelbergPack.BoundingSumPos := SelbergPackBridge.boundingSumPos
theorem n109 : SelbergPack.BoundingSumGeSumDiv := SelbergPackBridge.boundingSumGeSumDiv
theorem n110 : SelbergPack.RemSumLeOfConst := SelbergPackBridge.remSumLeOfConst

end AuditCR
