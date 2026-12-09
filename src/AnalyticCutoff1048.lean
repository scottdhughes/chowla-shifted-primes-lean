import Mathlib

namespace MuPrice1048

open Filter Asymptotics

theorem eventual_log_power_le_quarter_power (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A ≤ x ^ (1 / 4 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxp : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog A),
    abs_of_nonneg hxp, one_mul] using hx

theorem head_log_comparison {x d A : ℝ} (hx : 4 ≤ x) (hd : 0 < d)
    (hds : d ≤ Real.sqrt x) (hA : 0 < A) :
    2 ≤ x / d ∧
      Real.log (x / d) ^ (-A) ≤ (2 : ℝ) ^ A * Real.log x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq := Real.sq_sqrt hx0.le
  have hs2 : 2 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
  have hy : Real.sqrt x ≤ x / d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  refine ⟨hs2.trans hy, ?_⟩
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlh : 0 < (1 / 2 : ℝ) * Real.log x := by positivity
  have hlogs : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / d) := by
    have h := Real.log_le_log hspos hy
    rw [Real.log_sqrt hx0.le] at h
    linarith
  calc
    _ ≤ ((1 / 2 : ℝ) * Real.log x) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hlh hlogs (by linarith)
    _ = (2 : ℝ) ^ A * Real.log x ^ (-A) := by
      rw [Real.mul_rpow (by norm_num) hlx.le]
      congr 1
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
      rw [Real.rpow_neg (by norm_num), inv_inv]

end MuPrice1048
