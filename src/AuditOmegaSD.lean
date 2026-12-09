import OmegaSDPlanRoot
import ArithCombine1590
import ArithBwzLocal1590
import ArithDzInv1590
import ArithIdentity1590
import ArithMajorant1590
import ArithPins1590
import OmegaSDMeanPlanAdapter
import OmegaSDPf_Analytic
import OmegaSDPf_BinomDz
import OmegaSDPf_CauchyEst
import OmegaSDPf_CosIneq
import OmegaSDPf_EulerIneq
import OmegaSDPf_ExpSeries
import OmegaSDPf_Extraction
import OmegaSDPf_F1Analytic
import OmegaSDPf_Laplace
import OmegaSDPf_MajSeries
import OmegaSDPf_Orth
import OmegaSDPf_StirlingUpper
import OmegaSDPf_Taylor2
import OmegaSDPf_Value
import OwnerOmegaSDPins

/-!
# Audit term for OmegaSD

Every recorded proof composed into ONE term of the frozen `OmegaSD.Main`, with no plan hypothesis left.
-/

namespace AuditOmegaSD

open OmegaSDPlan

theorem bwzLocal : BwzLocal := OmegaSD1590.bwzLocal
theorem arithMaj : ArithMaj := OmegaSD1590.arithMaj bwzLocal OmegaSDPf_EulerIneq.main OmegaSDPf_MajSeries.main
theorem arith : Arith := OmegaSD1590.arith (OmegaSD1590.arithId OmegaSD1590.dzInv) arithMaj
theorem meanValue : MeanValue := OmegaSDMean3PlanAdapter.meanValue
theorem analytic : Analytic :=
  OmegaSDPf_Analytic.main (OmegaSDPf_F1Analytic.main arithMaj) OmegaSDPf_CauchyEst.main
theorem extraction : Extraction :=
  OmegaSDPf_Extraction.main_of OmegaSDPf_Orth.main OmegaSDPf_ExpSeries.main OmegaSDPf_Laplace.main
    OmegaSDPf_StirlingUpper.main OmegaSDPf_Taylor2.main
theorem value : Value := OmegaSDPf_Value.main_of OmegaSDPf_BinomDz.main bwzLocal arithMaj

/-- The frozen target. -/
theorem main : OmegaSD.Main := OmegaSDPlanRoot.main_of arith meanValue analytic extraction value

/-- The body, from the one named input. -/
theorem sdBody (h : OmegaSD.MV717) : OmegaSD.SDBody := main h

/-- The remaining recorded statements (not used by the root). -/
theorem planPin : PlanPin := OmegaSD1590.planPin bwzLocal
theorem cosIneq : CosIneq := OmegaSDPf_CosIneq.main
theorem convRegroup : ConvRegroup := OmegaSDMean3PlanAdapter.convRegroup
theorem logPowDiff : LogPowDiff := OmegaSDMean3PlanAdapter.logPowDiff

/-- The four frozen pins. -/
theorem dzPin : OmegaSD.DzPin := OwnerOmegaSDPins.dzPin
theorem hwPin : OmegaSD.HwPin := OwnerOmegaSDPins.hwPin
theorem gwPin : OmegaSD.GwPin := OwnerOmegaSDPins.gwPin
theorem sumPin : OmegaSD.SumPin := OwnerOmegaSDPins.sumPin

end AuditOmegaSD
