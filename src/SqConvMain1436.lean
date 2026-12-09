import SqConvIdentity1436
import SqConvEuler1436

noncomputable section
open Finset ArithmeticFunction Classical
namespace SqConv1436
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem smooth_moment_le {r : ℕ} (BB : Finset ℕ) (ψ : DirichletCharacter ℂ r)
    (hr : 1 ≤ r) (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (t : ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, weight (smoothCoeff (fun p => p ∈ BB) ψ u) t n ≤
      ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ BB),
        (n.divisors.card : ℝ) * (n : ℝ) ^ t := by
  rw [sum_filter]
  apply sum_le_sum
  intro n hn
  split_ifs with hs
  · rw [weight_apply]
    exact mul_le_mul_of_nonneg_right (norm_smoothCoeff _ ψ hr u hu n)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hzero : smoothCoeff (fun p => p ∈ BB) ψ u n = 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
        (smoothCoeff_cut (fun p => p ∈ BB) ψ u)
      simpa only [cut_apply, Smooth, hs, ite_false] using h.symm
    simp only [hs, ite_false, weight_apply, hzero, norm_zero, zero_mul, le_refl]

theorem coefficient_moment {r M D : ℕ} (BB : Finset ℕ) (ψ : DirichletCharacter ℂ r)
    (hr : 1 ≤ r) (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (w : ℝ)
    (hM0 : M ≠ 0) (hM : 2 ∣ M) (hD : D ∣ M) {ε : ℝ} (hε : ε ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖coefficient M BB D ψ u w n‖ * (n : ℝ) ^ (ε - 1) ≤
      uniformConstant M * ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ BB),
        (n.divisors.card : ℝ) * (n : ℝ) ^ (ε - 1) := by
  have hcut : ∑ n ∈ Icc 1 N,
      weight (cut (fun p => p ∉ BB) (sparse (alpha M D ψ w))) (ε - 1) n ≤ uniformConstant M := by
    apply le_trans _ (outside_moment_le ψ hr w hM0 hM hD hε N)
    apply sum_le_sum
    intro n hn
    exact mul_le_mul_of_nonneg_right (norm_cut_le _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change (∑ n ∈ Icc 1 N, weight
    (smoothCoeff (fun p => p ∈ BB) ψ u * cut (fun p => p ∉ BB) (sparse (alpha M D ψ w)))
    (ε - 1) n) ≤ _
  apply (moment_conv_le _ _ _ N).trans
  rw [mul_comm (uniformConstant M)]
  apply mul_le_mul (smooth_moment_le BB ψ hr u hu (ε - 1) N) hcut
  · exact sum_nonneg (fun n hn => weight_nonneg _ _ _)
  · exact sum_nonneg (fun n hn => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem main : SqPlan.ConvSplit := by
  intro ν hν
  refine ⟨uniformConstant (Cof2Plan.M0 1 ν), ?_⟩
  intro BB D hD r ψ hr u hu w
  have hM0 : Cof2Plan.M0 1 ν ≠ 0 := by
    simp only [Cof2Plan.M0, mul_one, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
      Int.natAbs_eq_zero]
    exact hν
  have hM : 2 ∣ Cof2Plan.M0 1 ν := by
    simp only [Cof2Plan.M0, mul_one]
    exact dvd_mul_right 2 ν.natAbs
  refine ⟨coefficient (Cof2Plan.M0 1 ν) BB D ψ u w, ?_, ?_⟩
  · intro n hn
    exact coefficient_identity _ BB D ψ u w hM hn
  · intro ε Z hε0 hε
    exact coefficient_moment BB ψ hr u hu w hM0 hM hD hε ⌊Z⌋₊

end SqConv1436
