import AmpPartIProof
import AmpPinsProof
import AmpResults243
import BandProduct1030
import DyadicSumProof1031
import FormsLocal1019
import LocalCheck6
import LocalCheck7
import LocalCheck8
import MainFromRoot1029
import MarkedProbe1023
import MarkedSplitProof1031
import MobBridge1017
import MobDefsPins1034
import Opus1032Main
import Opus1032Root
import RegMobDefs996
import Root1029
import SelbergPackBridge
import SelbergPackPins
import SieveBoth1018
import SieveTwo1018

/-!
Outside audit of Mobius. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditMO

theorem n109 : MobPlan.RootMob := MobRootLocal1029.root
theorem n24 : Amp.PartI := Amp.partI_proof
theorem n26 : Amp.PartII := Amp.partII243
theorem n29 : Amp.PartIII := Amp.partIII243
theorem n78 : MobPlan.AmpBridge := MobProbe1017.ampBridge_from_pack n24 n26 n29
theorem n82 : MobPlan.FormsReduction := MobProbe1019.formsReduction
theorem n77 : MobPins.MobTypeMultD := LocalAll.pinMobTypeMultD
theorem n85 : MobPlan.MarkedTerm := MarkedProbe1023.main n77
theorem n38 : SelbergPack.FundamentalTheoremSimple := SelbergPackBridge.fundamental
theorem n86 : MobPlan.SieveOne := SieveProbe1018.sieve_one_from_fundamental n38
theorem n90 : MobPlan.BandProduct := BandPort1030.main
theorem n103 : MobPlan.DyadicSum := Opus1031Dyadic.dyadicSum
theorem n102 : MobPlan.MarkedSplit := Opus1031Marked.markedSplit
theorem n51 : Mob.Main := MobRootLocal1029.main_from_root n109 n78 n82 n85 n86 n90 n103 n102
theorem n108 : MobPlan.RootChowla := Opus1032.rootChowla
theorem n88 : MobPlan.SieveTwo := SieveProbe1018.sieve_two n38
theorem n52 : Mob.MainChowla := Opus1032Main.mainChowla_of_root n108 n78 n82 n85 n88 n90 n103 n102
theorem n20 : Amp.DefsPins := Amp.defsPins_proof
theorem n40 : SelbergPack.DefsPins := SelbergPackPins.pins
theorem n42 : SelbergPack.BoundingSumPos := SelbergPackBridge.boundingSumPos
theorem n44 : SelbergPack.BoundingSumGeSumDiv := SelbergPackBridge.boundingSumGeSumDiv
theorem n49 : True := Reg996M.registerMobDefs
theorem n73 : MobPins.MultDMuLiouville := LocalAll.pinMultD
theorem n75 : MobPins.AtIntPin := LocalAll.pinAtInt
theorem n76 : MobPlan.DefsPins := MobPins1034.main
theorem n81 : MobPins.MobTypeScale := LocalAll.pinMobTypeScale
theorem n84 : MobPins.VThreeV3 := LocalAll.pinV3
theorem n87 : MobPins.MuMuTwo := LocalAll.pinMuMuTwo
theorem n89 : MobPins.LiveFun := LocalAll.pinLiveFun
theorem n91 : MobPins.LiveStep0 := LocalS0.liveStep0
theorem n93 : MobPins.LiveBands := LocalLB.liveBands

end AuditMO
