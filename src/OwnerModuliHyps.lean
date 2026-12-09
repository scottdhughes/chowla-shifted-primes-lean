import ModuliDefs
import AuditNoShiuFinal
import AuditMertensFinal
import AuditFundLemma
import BDataConstruction
import DyadicPrimesJob
import PrimesAPJob
import Psi1395
import AuditSqTwist

/-!
Audit bridges for Moduli: the hypotheses of `Moduli.Main`, each from a statement that is already
kernel-checked. `final` is the whole composition with the module's target as a variable.
-/

namespace OwnerModuliHyps

open Finset

/-- The Mertens band estimate of Mertens, in the frozen file's words. -/
theorem bandEst : Moduli.BandEst :=
  (MertensV3.Transfer.partialSummation MertensV3.corePins Band.vsumPins).2.2
    (MertensV3.first_of (MertensV3.factorialBounds_of MertensV3.corePins)
      (MertensV3.legendreComparison_of (MertensV3.correctionPins_of MertensV3.corePins))
      (MertensV3.correctionBound_of (MertensV3.correctionPins_of MertensV3.corePins)))

/-- Primes in dyadic intervals. -/
theorem dyadicIn : Moduli.DyadicIn := DyadicPrimesJob.dyadic_real

/-- The band data of the chain with the frozen file's bands. -/
@[reducible] noncomputable def data (K0 : ℕ) (c : ℝ) (w : Fin K0 → ℝ) : Dirty.Data :=
  ⟨K0, 0, fun i => Moduli.band c (w i), w, 0, BNonVacProof.onePosition, BNonVacProof.oneCompanion⟩

lemma mem_P_iff (K0 : ℕ) (c : ℝ) (w : Fin K0 → ℝ) (i : Fin K0) (p : ℕ) :
    p ∈ Dirty.P (data K0 c w) i ↔ p ∈ Moduli.band c (w i) := by
  unfold Dirty.P data Moduli.band
  simp only [Finset.mem_filter]
  tauto

lemma lw_eq (w : ℝ) (n : ℕ) : Cof2.Lw w n = Moduli.Lw w n := rfl

lemma sh_eq (K0 : ℕ) (c : ℝ) (w : Fin K0 → ℝ) (G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ) :
    ThmCof.Sh (data K0 c w) (EngineEnd.sig fun _ => 1) G ν x h = Moduli.Sh K0 c w G ν x h := by
  classical
  unfold ThmCof.Sh Moduli.Sh
  let e : ((i : Fin (data K0 c w).K) → {p : ℕ // p ∈ Dirty.P (data K0 c w) i}) ≃
      ((i : Fin K0) → {p : ℕ // p ∈ Moduli.band c (w i)}) :=
    Equiv.piCongrRight fun i => Equiv.subtypeEquivRight (mem_P_iff K0 c w i)
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  have hav : TypeI.av a = ∏ i, (e a i).1 := rfl
  have hsig : EngineEnd.sig (fun _ => (1 : ℂ)) (TypeI.av a) = 1 := by
    unfold EngineEnd.sig; simp
  rw [hsig, one_mul, hav]

/-- Theorem thm:cofactor, second display, in the frozen file's words. -/
theorem cofIn (h : ThmCof.Std2Body) : Moduli.CofIn := by
  intro A hA
  obtain ⟨B, hB⟩ := h A hA
  refine ⟨B, ?_⟩
  intro c κ θ hc hθ hθ2 hκ hκθ hκ3
  obtain ⟨K0, hK0, hν⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
  refine ⟨K0, hK0, ?_⟩
  intro ν hν0
  obtain ⟨C, x0, hx⟩ := hν ν hν0
  refine ⟨C, x0, ?_⟩
  intro x hxx w wc ht hθw hwc1 hwc2
  have key := hx x hxx (data K0 c w) rfl (fun _ => 1) wc ⟨fun i => rfl, ht, hθw⟩
    (fun p => by simp) hwc1 hwc2
  have hG : (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw wc n : ℝ)) : ℂ)) =
      (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw wc n : ℝ)) : ℂ)) := rfl
  calc ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        ‖Moduli.Sh K0 c w (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Moduli.Lw wc n : ℝ)) : ℂ)) ν x h‖
      = ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
        ‖ThmCof.Sh (data K0 c w) (EngineEnd.sig fun _ => 1)
          (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Cof2.Lw wc n : ℝ)) : ℂ)) ν x h‖ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [sh_eq, hG]
    _ ≤ C * x * Real.log x ^ (-A) := key

/-- The cofactor theorem's second display from the four literature inputs of the chain (no Shiu). -/
theorem cofInFinal (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz) (hs : ArcsMS.SWIK) :
    Moduli.CofIn := cofIn (AuditNoShiuFinal.std hF hk hf hs).2

/-- Primes in progressions from the bound for twisted sums of `Λ`. -/
theorem apIn (h : Sq.PsiBody) : Moduli.APIn := PrimesAPJob.apBody (T3Psi1395.main h)

/-- Primes in progressions from the Siegel–Walfisz input of the chain. -/
theorem apInFinal (hs : ArcsMS.SWIK) : Moduli.APIn := apIn (AuditSqTwist.mainPsi hs)

/-- The whole composition: the module's target, applied to audited terms, gives the first claim of the corollary
from the four literature inputs of the chain. -/
theorem final (hMain : Moduli.Main) (hF : ArcsZS.FordZeta) (hk : ArcsMS.KhaleZF) (hf : ArcsMS.FordHurwitz)
    (hs : ArcsMS.SWIK) : Moduli.ModuliBody :=
  hMain (cofInFinal hF hk hf hs) (apInFinal hs) AuditFundLemma.lower dyadicIn bandEst

end OwnerModuliHyps
