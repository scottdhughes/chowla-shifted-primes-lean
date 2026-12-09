import Mathlib
import CramerNonvacuity1116

/-!
Proof of the frozen statement `CramerNonvacuity1116.WRange` (graph node n47).

Witness: `w = (log x) ^ B0`. Writing `L = log x`, the lower bound holds with
equality, and the upper bound `L ^ B0 ≤ exp (L ^ (1/2))` follows from
`L ^ B0 = exp (log L * B0)` (valid for `L > 0`) and `B0 * log L ≤ L ^ (1/2)`,
which holds for all large `L` because `log =o[atTop] (· ^ (1/2))`.
No case split on the sign of `B0` is needed: the bound
`(|B0| + 1) * |log L| ≤ L ^ (1/2)` covers every real `B0`.
-/

namespace CramerWRangeProof1131

open Real Filter Asymptotics

/-- For every real `B0`, eventually in `L`, `B0 * log L ≤ L ^ (1/2)`. -/
theorem eventually_mul_log_le_rpow_half (B0 : ℝ) :
    ∀ᶠ L : ℝ in atTop, B0 * Real.log L ≤ L ^ (1 / 2 : ℝ) := by
  have hpos : (0 : ℝ) < |B0| + 1 := by positivity
  have hc : (0 : ℝ) < 1 / (|B0| + 1) := by positivity
  have hO := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def hc
  filter_upwards [hO, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  have hs : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL0 _
  rw [Real.norm_of_nonneg hs, Real.norm_eq_abs] at hL
  -- hL : |log L| ≤ 1 / (|B0| + 1) * L ^ (1/2)
  have h1 : (|B0| + 1) * |Real.log L| ≤ L ^ (1 / 2 : ℝ) := by
    calc (|B0| + 1) * |Real.log L|
        ≤ (|B0| + 1) * (1 / (|B0| + 1) * L ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL hpos.le
      _ = L ^ (1 / 2 : ℝ) := by
          rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
  have h2 : B0 * Real.log L ≤ |B0| * |Real.log L| := by
    calc B0 * Real.log L ≤ |B0 * Real.log L| := le_abs_self _
      _ = |B0| * |Real.log L| := abs_mul _ _
  have h3 : |B0| * |Real.log L| ≤ (|B0| + 1) * |Real.log L| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  exact h2.trans (h3.trans h1)

/-- The frozen statement of node n47. -/
theorem wRange : CramerNonvacuity1116.WRange := by
  intro B0
  have hev := Real.tendsto_log_atTop.eventually
    ((eventually_mul_log_le_rpow_half B0).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨a, ha⟩ := eventually_atTop.mp hev
  refine ⟨max a 2, lt_of_lt_of_le (by norm_num) (le_max_right a 2), ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := ha x (le_trans (le_max_left a 2) hx)
  refine ⟨Real.log x ^ B0, le_refl _, ?_⟩
  rw [Real.rpow_def_of_pos h2 B0]
  exact Real.exp_le_exp.mpr ((mul_comm (Real.log (Real.log x)) B0).trans_le h1)

end CramerWRangeProof1131
