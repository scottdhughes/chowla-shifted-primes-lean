import AuditOmModel
import AuditOmegaSD
import AuditMobFinal
import AuditC2
import OwnerOmFinalPins
import OmFinalPi1631
import RecipAbs1218
import OwnerOmFinalClass
import CramerPrimePowersLocal
import Om1634R3
import Om1634R3S
import Om1634R2
import Om1634R4
import RomegaPollack1633
import Om1640Root
import OmFinalGConv1626
import OwnerOmFinalComb
import OmF0Pf1636
import Pre1630Plan
import BandProduct1030
import MarkedSplitProof1031
import AmpBridgeClose1252
import OmFinalF41635
import CramerParamsLocal
import OmFinalF51635
import OmFinalF6P1643
import OmFinalF71635
import OmF8Pf1636
import OmFinalRoot1637
import OmDefsPinPf1636
import OwnerSqModelPins
import OmegaSDPf_BinomDz
import OmegaSDPf_StirlingUpper

/-!
# Audit term for OmFinal: every declaration named by a verified module, composed with no plan
hypothesis left, for the three frozen targets and the pins; then the whole result (the count of primes with
Ω(p + 2) = k, cor:additive part 2) from the named literature inputs of the chain, with the audit terms of
OmegaSD and OmModel.
-/

namespace AuditOmFinal

theorem gPin : OmFinal.GPin := OwnerOmFinalPins.gPin
theorem mainFinalPi : OmFinal.MainFinalPi := OmFinalPi1631.mainFinalPi
theorem recipAbs : TruncPlan.RecipAbs := Opus1218S2.recipAbs
theorem dCClass : Trunc.DCClass := OwnerOmFinalClass.dcClass
theorem primePowers : CramerPlan.PrimePowers := CramerPrimePowersLocal.primePowers
theorem r3 : OmFinalPlan.R3 := Om1634R3.r3
theorem r3S : OmFinalPlan.R3S := Om1634R3S.r3s
theorem r2 : OmFinalPlan.R2 := Om1634R2.r2_of primePowers
theorem r4 : OmFinalPlan.R4 := Om1634R4.r4_of r3 r3S
theorem r5 : OmFinalPlan.R5 := RomegaPollack1633.r5_of dCClass recipAbs
theorem r6 : OmFinalPlan.R6 := RomegaPollack1633.r6_of dCClass recipAbs
theorem mainRomega : OmFinal.MainRomega := Om1640Root.mainRomega_of recipAbs r2 r3 r3S r4 r5 r6
theorem gConvPin : OmFinal.GConvPin := OmFinalGConv1626.gConvPin
theorem combPin : OmFinal.CombPin := OwnerOmFinalComb.combPin
theorem f0 : OmFinalPlan.F0 := OmF0Pf1636.f0
theorem f3 : OmFinalPlan.F3 := Pre1630P.f3
theorem bandProduct : MobPlan.BandProduct := BandPort1030.main
theorem markedSplit : MobPlan.MarkedSplit := Opus1031Marked.markedSplit
theorem ampBridge : MobPlan.AmpBridge := Fable1252Amp.ampBridge
theorem f4 : OmFinalPlan.F4 := OmFinalF41635.f4_of f0 bandProduct markedSplit ampBridge
theorem params : CramerPlan.Params := CramerParamsLocal.params
theorem reindexPin : OmFinal.ReindexPin := OwnerOmFinalComb.reindexPin
theorem f5 : OmFinalPlan.F5 := OmFinalF51635.f5_of f3 f4 params
theorem f6 : OmFinalPlan.F6 := OmFinalF6P1643.f6_r reindexPin
theorem f7 : OmFinalPlan.F7 := OmFinalF71635.f7
theorem f8 : OmFinalPlan.F8 := OmF8Pf1636.f8_of primePowers
theorem f9 : OmFinalPlan.F9 := Pre1630P.f9_of_f7 f7
theorem mainFinal : OmFinal.MainFinal := OmFinalRoot1637.root combPin f0 f5 f6 f7 f8 f9
theorem cntPin : OmFinal.CntPin := OwnerOmFinalPins.cntPin
theorem mainPin : OmFinal.MainPin := OwnerOmFinalPins.mainPin
theorem defsPin : OmFinalPlan.DefsPin := OmDefsPinPf1636.defsPin
theorem vwBounds : SqModel.VwBounds := OwnerSqModelPins.vwBounds
theorem binomDz : OmegaSDPlan.BinomDz := OmegaSDPf_BinomDz.main
theorem stirlingUpper : OmegaSDPlan.StirlingUpper := OmegaSDPf_StirlingUpper.main

-- the whole result from the named inputs
theorem romegaBody (hP : Trunc.Pollack11) : OmFinal.RomegaBody := mainRomega hP
theorem finalBody (hP : Trunc.Pollack11) (hMV : OmegaSD.MV717) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF)
    (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : OmFinal.FinalBody :=
  mainFinal (romegaBody hP) (AuditOmModel.markedCofBody hF hk hf hs) (AuditOmModel.markedModelBody hs)
    (AuditOmegaSD.sdBody hMV) AuditMobFinal.vThree AuditC2.n54
theorem finalPiBody (hPNT : OmFinal.PNT) (hP : Trunc.Pollack11) (hMV : OmegaSD.MV717) (hF : ArcsZS.FordZeta)
    (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) : OmFinal.FinalPiBody :=
  mainFinalPi hPNT (finalBody hP hMV hF hk hf hs)

end AuditOmFinal
