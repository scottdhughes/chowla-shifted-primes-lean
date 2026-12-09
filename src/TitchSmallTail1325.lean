import TitchPlan

namespace TitchSmallTail1325
open Finset Titch

lemma monomial_bound (j : ℕ) (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    y * (|Real.log y| ^ j / (j.factorial : ℝ)) ≤ 2 ^ j * y ^ (1 / 2 : ℝ) := by
  have hl : Real.log y ≤ 0 := Real.log_nonpos hy.le hy1
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ -Real.log y / 2 by linarith) j
  have ha : |Real.log y| = 2 * (-Real.log y / 2) := by rw [abs_of_nonpos hl]; ring
  have hh : y * Real.exp (-Real.log y / 2) = y ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hy, ← Real.exp_log hy, ← Real.exp_add]
    congr 1
    rw [Real.log_exp]
    ring
  calc
    y * (|Real.log y| ^ j / (j.factorial : ℝ)) =
        (y * 2 ^ j) * ((-Real.log y / 2) ^ j / (j.factorial : ℝ)) := by rw [ha, mul_pow]; ring
    _ ≤ (y * 2 ^ j) * Real.exp (-Real.log y / 2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 2 ^ j * y ^ (1 / 2 : ℝ) := by rw [mul_assoc, mul_left_comm y, hh]

theorem smallTail : TitchPlan.SmallTail := by
  intro k _
  refine ⟨∑ j ∈ range k, (2 : ℝ) ^ j * ‖resCoeff k (fun _ => 1) (k - 1 - j)‖, ?_⟩
  intro y hy hy1
  unfold ResPoly
  rw [mul_sum]
  calc
    ‖∑ j ∈ range k, (y : ℂ) * ((Real.log y : ℂ) ^ j / (j.factorial : ℂ) *
        resCoeff k (fun _ => 1) (k - 1 - j))‖ ≤
        ∑ j ∈ range k, ‖(y : ℂ) * ((Real.log y : ℂ) ^ j / (j.factorial : ℂ) *
        resCoeff k (fun _ => 1) (k - 1 - j))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range k, (2 ^ j * y ^ (1 / 2 : ℝ)) *
        ‖resCoeff k (fun _ => 1) (k - 1 - j)‖ := by
      apply sum_le_sum
      intro j hj
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, abs_of_pos hy]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (monomial_bound j y hy hy1) (norm_nonneg _)
    _ = (∑ j ∈ range k, 2 ^ j * ‖resCoeff k (fun _ => 1) (k - 1 - j)‖) *
        y ^ (1 / 2 : ℝ) := by rw [sum_mul]; apply sum_congr rfl; intros; ring

end TitchSmallTail1325
