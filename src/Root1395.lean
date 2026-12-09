import SqTwistPlan
namespace T31395
open Finset

lemma log_rpow_bound (A : ℝ) (hA : 0 < A) (t : ℝ) (ht : 2 ≤ t) :
    Real.log t ^ (A + 1) ≤ (2 * (A + 1)) ^ (A + 1) * Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hB : 0 < 2 * (A + 1) := by positivity
  have he : 0 < (2 * (A + 1))⁻¹ := inv_pos.mpr hB
  have h := Real.log_le_rpow_div ht0.le he
  have hp := Real.rpow_le_rpow hL.le h (by linarith : 0 ≤ A + 1)
  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ht0.le, inv_inv] at hp
  have hexp : (2 * (A + 1))⁻¹ * (A + 1) = (1 / 2 : ℝ) := by
    field_simp
  rw [hexp, ← Real.sqrt_eq_rpow] at hp
  simpa [mul_comm] using hp

lemma sqrt_log_bound (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t →
      Real.sqrt t * Real.log t ≤ K * t * Real.log t ^ (-A) := by
  refine ⟨(2 * (A + 1)) ^ (A + 1), by positivity, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hp := mul_le_mul_of_nonneg_right (log_rpow_bound A hA t ht)
    (show 0 ≤ Real.sqrt t * Real.log t ^ (-A) by positivity)
  have hx : Real.log t ^ (A + 1) * Real.log t ^ (-A) = Real.log t := by
    rw [← Real.rpow_add hL]
    norm_num
  have hs := Real.sq_sqrt ht0
  calc
    Real.sqrt t * Real.log t = Real.log t ^ (A + 1) *
        (Real.sqrt t * Real.log t ^ (-A)) := by calc
          _ = Real.sqrt t * (Real.log t ^ (A + 1) * Real.log t ^ (-A)) := congrArg _ hx.symm
          _ = _ := by ring
    _ ≤ ((2 * (A + 1)) ^ (A + 1) * Real.sqrt t) *
        (Real.sqrt t * Real.log t ^ (-A)) := hp
    _ = (2 * (A + 1)) ^ (A + 1) * t * Real.log t ^ (-A) := by
      calc
        _ = (2 * (A + 1)) ^ (A + 1) * (Real.sqrt t ^ 2) * Real.log t ^ (-A) := by ring
        _ = _ := by rw [hs]

 theorem root (h30 : SqTwistPlan.LamSplit) (h31 : SqTwistPlan.PsiNonprincipal)
    (h32 : SqTwistPlan.TwistChi4) : SqTwistPlan.LamPrimeSum := by
  intro hPsi A hA
  obtain ⟨C, hC⟩ := h31 hPsi A hA
  obtain ⟨K, hK, hKt⟩ := sqrt_log_bound A hA
  refine ⟨(5 / 2) * C + K, ?_⟩
  intro q χ hq hχ t ht
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht0 : 0 ≤ t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  obtain ⟨ψ, hψ, he⟩ := h32 q χ hq hχ
  have hc := hC q χ hq hχ.1 t ht
  have hp := hC (4 * q) ψ (by omega) hψ t ht
  have hs := h30 q χ t (by linarith)
  have heq : (∑ n ∈ Icc 1 ⌊t⌋₊, ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
      ∑ n ∈ Icc 1 ⌊t⌋₊,
        χ n * ((ZMod.χ₄ n : ℤ) : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    apply sum_congr rfl
    intro n hn
    rw [he n]
  rw [heq] at hp
  push_cast at hp
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hh := norm_add_le
    (∑ n ∈ Icc 1 ⌊t⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ))
    (∑ n ∈ Icc 1 ⌊t⌋₊, χ n * ((ZMod.χ₄ n : ℤ) : ℂ) *
      (ArithmeticFunction.vonMangoldt n : ℂ))
  have htri := norm_le_norm_sub_add
    (∑ d ∈ Icc 1 ⌊t⌋₊, SqTwistPlan.lam χ d)
    ((1 / 2 : ℂ) * ((∑ n ∈ Icc 1 ⌊t⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) +
      ∑ n ∈ Icc 1 ⌊t⌋₊, χ n * ((ZMod.χ₄ n : ℤ) : ℂ) *
        (ArithmeticFunction.vonMangoldt n : ℂ)))
  rw [norm_mul, hhalf] at htri
  have hk := hKt t ht
  have hKq : K * t * Real.log t ^ (-A) ≤ K * (q : ℝ) * t * Real.log t ^ (-A) := by
    nlinarith [mul_nonneg hK (show 0 ≤ t * Real.log t ^ (-A) by positivity)]
  nlinarith
end T31395
