import SqModelPlan
import SqMarkedCert1434

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

lemma ledger (P : Finset ℕ) (L A C r y U : ℝ) (t : ℕ → ℂ)
    (hL : 0 < L) (hC : 0 ≤ C) (hr : 0 ≤ r) (hy : 0 ≤ y) (hU : 0 ≤ U)
    (hmass : ∑ a ∈ P, (1 : ℝ)/(a : ℝ) ≤ Real.log L)
    (hUbound : U ≤ L^(2 : ℝ)) (hlog : Real.log L ≤ L^(1/2 : ℝ))
    (ht : ∀ a ∈ P, ‖t a‖ ≤ (4*C*r*y*L^(-(A+5/2))*U)/(a : ℝ)) :
    ‖∑ a ∈ P, t a‖ ≤ 4*C*r*y*L^(-A) := by
  have hcoef : 0 ≤ 4*C*r*y*L^(-(A+5/2)) := by positivity
  have hcoefU : 0 ≤ 4*C*r*y*L^(-(A+5/2))*U := mul_nonneg hcoef hU
  have hlog0 : 0 ≤ Real.log L := by
    have hsum0 : 0 ≤ ∑ a ∈ P, (1 : ℝ)/(a : ℝ) := sum_nonneg (fun a _ => by positivity)
    linarith
  calc ‖∑ a ∈ P, t a‖ ≤ ∑ a ∈ P, ‖t a‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ P, (4*C*r*y*L^(-(A+5/2))*U)/(a : ℝ) := sum_le_sum ht
    _ = (4*C*r*y*L^(-(A+5/2))*U) * ∑ a ∈ P, (1 : ℝ)/(a : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      ring
    _ ≤ (4*C*r*y*L^(-(A+5/2))*U) * Real.log L := mul_le_mul_of_nonneg_left hmass hcoefU
    _ ≤ (4*C*r*y*L^(-(A+5/2))*L^(2 : ℝ)) * L^(1/2 : ℝ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hUbound hcoef) hlog hlog0
      positivity
    _ = 4*C*r*y*L^(-A) := by
      have hpow : L^(-(A+5/2)) * L^(2 : ℝ) * L^(1/2 : ℝ) = L^(-A) := by
        rw [← Real.rpow_add hL,← Real.rpow_add hL]
        congr 1
        exact SqMarkedCert1434.exponents A
      calc _ = (4*C*r*y) * (L^(-(A+5/2)) * L^(2 : ℝ) * L^(1/2 : ℝ)) := by ring
        _ = _ := by rw [hpow]

end SqMarked1434
