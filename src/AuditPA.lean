import GateCZ1179
import GateCramer1179
import GateLog1179
import GateLower1179
import GateModel1179
import GateProd1179
import GateUpper1179
import MertensRecip1184
import NonVac1174
import ParPinPf1
import ParPinPf2
import ParPinPf3
import ParPinPf4
import ParPinPf5
import ParPinPf6
import ParPinPf7
import ParPinPf8
import ParPinPf9
import Price1172FI
import Price1172MA
import RegisterArcL2Defs1187
import RegisterCof2Defs1183
import RegisterCofDefs1185
import RegisterCountDefs1181
import RegisterCramerDefs1183
import RegisterDirtyDefs1181
import RegisterDirtyGen1181
import RegisterEngAsmDefs1187
import RegisterEngineB1181
import RegisterEngineDefs1181
import RegisterMertensCoreDefs1169
import RegisterMertensCorrectionBoundDefs1169
import RegisterMertensCorrectionDefs1169
import RegisterMertensFactorialDefs1169
import RegisterMertensFirstDefs1169
import RegisterMertensLegendreDefs1169
import RegisterMertensV31169
import RegisterMertensV3TransferDefs1169
import RegisterMobDefs1183
import RegisterMsDefs1181
import RegisterParDefs1165
import RegisterRegDefs1165
import RegisterRootDefs1181
import RegisterRootTargets4611181
import RegisterRoughDefs1185
import RegisterTypeIDefs1187
import RegisterVsumDefs1169
import RegisterZsDefs1187
import RegisterZsTargets1187
import RootAdd1174
import RootLWW1174
import RootMuLam1174
import RootPi1174

/-!
Outside audit of Parity. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
-/
namespace AuditPA

theorem n1 : True := ParRegistration.registerRegDefs
theorem n2 : True := ParReg1181.registerCountDefs
theorem n3 : True := ParReg1181.registerDirtyGen
theorem n4 : True := ParReg1181.registerDirtyDefs
theorem n5 : True := ParReg1181.registerEngineDefs
theorem n6 : True := ParReg1181.registerRootDefs
theorem n7 : True := ParReg1181.registerEngineB
theorem n8 : True := ParReg1181.registerRootTargets461
theorem n21 : True := ParReg1181.registerMsDefs
theorem n25 : True := ParReg1187.registerZsDefs
theorem n26 : True := ParReg1187.registerZsTargets
theorem n27 : True := ParReg1187.registerArcL2Defs
theorem n28 : True := ParReg1187.registerEngAsmDefs
theorem n30 : True := ParReg1187.registerTypeIDefs
theorem n31 : True := ParReg1185.registerRoughDefs
theorem n32 : True := ParReg1185.registerCofDefs
theorem n33 : True := ParReg1183.registerCof2Defs
theorem n34 : True := ParMertensRegistration.registerVsumDefs
theorem n35 : True := ParReg1183.registerMobDefs
theorem n36 : True := ParReg1183.registerCramerDefs
theorem n37 : True := ParRegistration.registerParDefs
theorem n38 : ParPins.CramerPin := ParPinPf1.cramerPin
theorem n39 : ParPlan.ChebUpper := GateUpper1179.main
theorem n42 : ParPlan.ChebLower := GateLower1179.main
theorem n44 : ParPins.AtIntPin := ParPinPf2.atIntPin
theorem n46 : ParPlan.MertensRecip := Recip1184.mertensRecip
theorem n47 : ParPins.MuLamPin := ParPinPf3.muLamPin
theorem n50 : ParPlan.CZLog := GateCZ1179.main n46
theorem n48 : ParPlan.MertensProd := GateProd1179.main n50
theorem n49 : ParPins.RZPin := ParPinPf4.rzPin
theorem n53 : ParPins.LwPin := ParPinPf5.lwPin
theorem n55 : ParPlan.CramerStep := GateCramer1179.main
theorem n56 : True := ParMertensRegistration.registerMertensCoreDefs
theorem n64 : ParPins.CZPin := ParPinPf6.czPin
theorem n58 : ParPlan.ModelBound := GateModel1179.main n50 n47 n49 n64
theorem n59 : True := ParMertensRegistration.registerMertensFirstDefs
theorem n62 : ParPlan.LogRemoval := GateLog1179.main
theorem n65 : True := ParMertensRegistration.registerMertensFactorialDefs
theorem n66 : ParPlan.FourierInd := Price1172.fourierInd
theorem n67 : ParPins.PiPin := ParPinPf7.piPin
theorem n68 : True := ParMertensRegistration.registerMertensCorrectionDefs
theorem n69 : ParPlan.MultOfAdditive := Price1172.multOfAdditive
theorem n70 : ParPins.AddOnePin := ParPinPf8.addOnePin
theorem n71 : ParPlan.AddNonVac := NonVac1174.addNonVac
theorem n72 : ParPins.MuSumPin := ParPinPf9.muSumPin
theorem n73 : True := ParMertensRegistration.registerMertensLegendreDefs
theorem n75 : True := ParMertensRegistration.registerMertensCorrectionBoundDefs
theorem n76 : Par.MainMu := Root1174.mainMu_of n55 n58 n62 n47
theorem n77 : Par.MainLam := Root1174.mainLam_of n55 n58 n62 n47
theorem n78 : Par.MainPi := Root1174.mainPi_of n42
theorem n79 : True := ParMertensRegistration.registerMertensV3TransferDefs
theorem n80 : Par.MainLWW := Root1174.mainLWW
theorem n81 : True := ParMertensRegistration.registerMertensV3
theorem n82 : Par.MainAdd := Root1174.mainAdd_of n66 n69

end AuditPA
