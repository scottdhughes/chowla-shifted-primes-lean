import OmFinalPlan

/-!
# Proof of `OmFinalPlan.F0`

`theorem f0 : OmFinalPlan.F0`; no `--uses`. Fresh namespace `OmF0Pf1636`; imports the frozen plan file only.

`Q(α) = α log α − α + 1`, `r(α) = min(2α, 3/2)`, `E(α) = r/2 − 1 − α log r + Q(α)`,
`3 δ(a) = min(a log 2, 9/4 − 3 log 2)`.
* (i) `α ≤ 3/4` (`2α ≤ 3/2`): `E(α) = −α log 2 ≤ −a log 2 ≤ −3δ(a)`.
 `α > 3/4`: `E(α) = 3/4 + α t − α`, `t = log α − log(3/2)`, and it suffices that `E(α) ≤ 3 log 2 − 9/4`.
 For `α ≤ 3/2`: `t ≤ 2α/3 − 1` (`log u ≤ u − 1`), so `E ≤ 2α²/3 − 2α + 3/4 ≤ −3/8 ≤ 3 log 2 − 9/4`
 (`(α − 3/4)(9/4 − α) ≥ 0`, `log 2 ≥ 5/8`). For `α ≥ 3/2`: `0 ≤ t ≤ log 2 − 1 + α/3`
 (`log(3/α) ≥ 1 − α/3`), so `α t ≤ 3t ≤ 3 log 2 − 3 + α` (`(3 − α) t ≥ 0`): the tangent at `α = 3`.
* (ii) `Q ≥ 0` from `log α ≥ 1 − 1/α`; `Q(α) ≤ α(log 3 − 1) + 1 ≤ 3 log 3 − 2 ≤ 13/10` from `1 < log 3 < 11/10`
 (`e^{11/10} ≥ 2.7182818283 · (1 + 1/10 + 1/200) > 3`).
* (iii) `0 < δ(a)` from `log 2 < 3/4`; `δ(a) ≤ (9/4 − 3 log 2)/3 ≤ 1/10` from `log 2 ≥ 0.65`.
Both bounds in (i) are attained: at `α = a` when `a log 2 ≤ 9/4 − 3 log 2`, at `α = 3` otherwise.
-/

namespace OmF0Pf1636

open OmFinalPlan

theorem log_three_lt : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : Real.exp (11 / 10) = Real.exp 1 * Real.exp (1 / 10) := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 := Real.quadratic_le_exp_of_nonneg (x := 1 / 10) (by norm_num)
  rw [h1]
  nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 10)]

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem dl_three (a : ℝ) : 3 * dl a = min (a * Real.log 2) (9 / 4 - 3 * Real.log 2) := by
  unfold dl; ring

theorem part3 (a : ℝ) (ha : 0 < a) : 0 < dl a ∧ dl a ≤ 1 / 10 := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  unfold dl
  constructor
  · apply div_pos _ (by norm_num)
    apply lt_min
    · exact mul_pos ha (by linarith)
    · linarith
  · have : min (a * Real.log 2) (9 / 4 - 3 * Real.log 2) ≤ 9 / 4 - 3 * Real.log 2 := min_le_right _ _
    linarith

theorem part2 (α : ℝ) (hα : 0 < α) (hα3 : α ≤ 3) : 0 ≤ Qf α ∧ Qf α ≤ 13 / 10 := by
  unfold Qf
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hα
    have h' : α * (1 - α⁻¹) ≤ α * Real.log α := mul_le_mul_of_nonneg_left h hα.le
    have e : α * (1 - α⁻¹) = α - 1 := by field_simp
    linarith
  · have hl : Real.log α ≤ Real.log 3 := Real.log_le_log hα hα3
    have h1 := one_lt_log_three
    have h2 := log_three_lt
    have h3 : α * Real.log α ≤ α * Real.log 3 := mul_le_mul_of_nonneg_left hl hα.le
    nlinarith [mul_nonneg (sub_nonneg.2 hα3) (sub_nonneg.2 h1.le)]

theorem part1 (a α : ℝ) (ha : 0 < a) (haα : a ≤ α) (hα3 : α ≤ 3) : Ef α ≤ -(3 * dl a) := by
  have hα : 0 < α := lt_of_lt_of_le ha haα
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  rw [dl_three]
  unfold Ef Qf rf
  rcases le_or_gt (2 * α) (3 / 2) with h | h
  · rw [min_eq_left h, Real.log_mul (by norm_num) hα.ne']
    have h4 : min (a * Real.log 2) (9 / 4 - 3 * Real.log 2) ≤ a * Real.log 2 := min_le_left _ _
    have h5 : a * Real.log 2 ≤ α * Real.log 2 := mul_le_mul_of_nonneg_right haα (by linarith)
    nlinarith
  · rw [min_eq_right h.le]
    have hm : min (a * Real.log 2) (9 / 4 - 3 * Real.log 2) ≤ 9 / 4 - 3 * Real.log 2 := min_le_right _ _
    suffices H : 3 / 2 / 2 - 1 - α * Real.log (3 / 2) + (α * Real.log α - α + 1) ≤
        3 * Real.log 2 - 9 / 4 by linarith
    have e : 3 / 2 / 2 - 1 - α * Real.log (3 / 2) + (α * Real.log α - α + 1) =
        3 / 4 + α * (Real.log α - Real.log (3 / 2)) - α := by ring
    rw [e]
    rcases le_or_gt α (3 / 2) with h' | h'
    · have htle : Real.log α - Real.log (3 / 2) ≤ 2 * α / 3 - 1 := by
        have h6 := Real.log_le_sub_one_of_pos (x := α / (3 / 2)) (by positivity)
        rw [Real.log_div hα.ne' (by norm_num)] at h6
        have e2 : α / (3 / 2) = 2 * α / 3 := by ring
        rw [e2] at h6
        exact h6
      have h7 := mul_le_mul_of_nonneg_left htle hα.le
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α - 3 / 4) (by linarith : (0 : ℝ) ≤ 9 / 4 - α)]
    · have ht0 : 0 ≤ Real.log α - Real.log (3 / 2) := by
        have := Real.log_le_log (by norm_num) h'.le
        linarith
      have htup : Real.log α - Real.log (3 / 2) ≤ Real.log 2 - 1 + α / 3 := by
        have h8 := Real.one_sub_inv_le_log_of_pos (x := 3 / α) (by positivity)
        rw [Real.log_div (by norm_num) hα.ne', inv_div] at h8
        have e3 : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
        rw [e3]
        linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 - α) ht0]

theorem f0 : OmFinalPlan.F0 :=
  ⟨fun a α ha haα hα3 => part1 a α ha haα hα3,
   fun α hα hα3 => part2 α hα hα3,
   fun a ha => part3 a ha⟩

end OmF0Pf1636

