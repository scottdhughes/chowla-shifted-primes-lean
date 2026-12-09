import AuditNoShiuFinal
import AuditCramerFinal
import AuditSharp
import AuditOpenItems
import AuditWMobFinal
import AuditWCramFinal
import FinalTitch
import FinalSqEval
import AuditPar2
import AuditParFinal
import AuditModuli
import AuditModuli2
import AuditModuliLow
import AuditOmFinal

/-! Standalone audit probe checking the elaborated signatures and axioms of all 32 headline
terms corresponding to *Two-point Chowla and multiplicative functions at shifted primes*. -/
set_option pp.fullNames true

#check @AuditNoShiuFinal.mobBody
#print axioms AuditNoShiuFinal.mobBody
#check @AuditNoShiuFinal.chowBody
#print axioms AuditNoShiuFinal.chowBody
#check @AuditNoShiuFinal.twoLam
#print axioms AuditNoShiuFinal.twoLam
#check @AuditNoShiuFinal.twoMu
#print axioms AuditNoShiuFinal.twoMu
#check @AuditNoShiuFinal.twoSignLam
#print axioms AuditNoShiuFinal.twoSignLam
#check @AuditNoShiuFinal.twoSignMu
#print axioms AuditNoShiuFinal.twoSignMu
#check @AuditNoShiuFinal.parMuPi
#print axioms AuditNoShiuFinal.parMuPi
#check @AuditNoShiuFinal.parLamPi
#print axioms AuditNoShiuFinal.parLamPi
#check @AuditNoShiuFinal.lww
#print axioms AuditNoShiuFinal.lww
#check @AuditOpenItems.thm_cofactor_joint
#print axioms AuditOpenItems.thm_cofactor_joint
#check @AuditOpenItems.thm_low_joint
#print axioms AuditOpenItems.thm_low_joint
#check @AuditNoShiuFinal.body1
#print axioms AuditNoShiuFinal.body1
#check @AuditCramerFinal.cramerBody
#print axioms AuditCramerFinal.cramerBody
#check @AuditSharp.body1
#print axioms AuditSharp.body1
#check @AuditOpenItems.prop_sharp_log
#print axioms AuditOpenItems.prop_sharp_log
#check @AuditOpenItems.prop_sharp_log_B0
#print axioms AuditOpenItems.prop_sharp_log_B0
#check @AuditOpenItems.cram_sharp_log
#print axioms AuditOpenItems.cram_sharp_log
#check @AuditOpenItems.cramer_and_sharp_range
#print axioms AuditOpenItems.cramer_and_sharp_range
#check @AuditWMobFinal.wMobBody
#print axioms AuditWMobFinal.wMobBody
#check @AuditWMobFinal.divMobBody
#print axioms AuditWMobFinal.divMobBody
#check @AuditWCramFinal.wCramBody
#print axioms AuditWCramFinal.wCramBody
#check @AuditWCramFinal.divCramBody
#print axioms AuditWCramFinal.divCramBody
#check @FinalTitch.titchBody
#print axioms FinalTitch.titchBody
#check @FinalSqEval.corSquares
#print axioms FinalSqEval.corSquares
#check @AuditPar2.body
#print axioms AuditPar2.body
#check @AuditParFinal.add
#print axioms AuditParFinal.add
#check @AuditModuli.moduliBody
#print axioms AuditModuli.moduliBody
#check @AuditModuli2.body
#print axioms AuditModuli2.body
#check @AuditModuliLow.body
#print axioms AuditModuliLow.body
#check @AuditOmFinal.finalBody
#print axioms AuditOmFinal.finalBody
#check @AuditOmFinal.finalPiBody
#print axioms AuditOmFinal.finalPiBody
#check @AuditOmFinal.romegaBody
#print axioms AuditOmFinal.romegaBody
