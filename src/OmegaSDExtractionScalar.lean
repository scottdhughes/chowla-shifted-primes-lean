import OmegaSDPlan

namespace OmegaSDExtractionScalar

theorem factorial_exp (hSt : OmegaSDPlan.StirlingUpper) (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) * Real.exp n ≤ Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n := by
  have he : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simp
  have h := mul_le_mul_of_nonneg_right (hSt n hn) (Real.exp_pos (n : ℝ)).le
  rw [he, div_pow] at h
  rw [he]
  calc
    _ ≤ _ := h
    _ = _ := by field_simp

theorem stirling_ratio (hSt : OmegaSDPlan.StirlingUpper) (y r : ℝ) (hy : 0 < y)
    (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) (hry : r * y = n) :
    Real.exp n / r ^ n ≤
      Real.exp 1 * Real.sqrt n * (y ^ n / (n.factorial : ℝ)) := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hpow : r ^ n * y ^ n = (n : ℝ) ^ n := by rw [← mul_pow, hry]
  apply (div_le_iff₀ (pow_pos hr n)).mpr
  apply (mul_le_mul_iff_right₀ hf).mp
  calc
    (n.factorial : ℝ) * Real.exp n ≤ Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n :=
      factorial_exp hSt n hn
    _ = (n.factorial : ℝ) * (Real.exp 1 * Real.sqrt n * (y ^ n / (n.factorial : ℝ)) * r ^ n) := by
      rw [← hpow]
      field_simp

theorem n_three_halves (n : ℝ) (hn : 0 < n) :
    n ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn,
    Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem remainder_ratio (hSt : OmegaSDPlan.StirlingUpper) (y r : ℝ) (hy : 0 < y)
    (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) (hry : r * y = n) :
    r ^ 2 * Real.exp n / (r ^ n * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      Real.exp 1 * (y ^ n / (n.factorial : ℝ)) * ((n : ℝ) / y ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hradius : r = (n : ℝ) / y := (eq_div_iff (ne_of_gt hy)).mpr hry
  have h := mul_le_mul_of_nonneg_right (stirling_ratio hSt y r hy hr n hn hry)
    (show 0 ≤ r ^ 2 / (n : ℝ) ^ ((3 : ℝ) / 2) by positivity)
  calc
    _ = Real.exp n / r ^ n * (r ^ 2 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ _ := h
    _ = _ := by
      rw [n_three_halves (n : ℝ) hn0, hradius]
      field_simp

theorem error_ratio (hSt : OmegaSDPlan.StirlingUpper) (y r : ℝ) (hy : 0 < y)
    (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) (hry : r * y = n) :
    Real.exp n / r ^ (n + 1) ≤ Real.exp 1 * (y ^ n / (n.factorial : ℝ)) * y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Real.sqrt_le_iff).mpr ⟨hn0.le, by nlinarith⟩
  have hradius : r = (n : ℝ) / y := (eq_div_iff (ne_of_gt hy)).mpr hry
  calc
    _ = (Real.exp n / r ^ n) / r := by rw [pow_succ]; ring
    _ ≤ (Real.exp 1 * Real.sqrt n * (y ^ n / (n.factorial : ℝ))) / r :=
      div_le_div_of_nonneg_right (stirling_ratio hSt y r hy hr n hn hry) hr.le
    _ ≤ (Real.exp 1 * (n : ℝ) * (y ^ n / (n.factorial : ℝ))) / r := by
      gcongr
    _ = _ := by rw [hradius]; field_simp
end OmegaSDExtractionScalar
