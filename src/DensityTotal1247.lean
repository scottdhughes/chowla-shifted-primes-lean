import DensityTools1247

namespace Sol1247Density
open Finset

theorem densityTotal : WPlan.DensityTotal := by
  intro F δ E0 x hF hx hden
  have h := hden 2 x le_rfl hx le_rfl
  have hs := prime_sum_split F 2 x (by norm_num) hx.le
  have hpos : 0 ≤ ∑ q ∈ (Icc 1 ⌊(2 : ℝ)⌋₊).filter Nat.Prime, F q / (q : ℝ) := by
    apply sum_nonneg
    intro q _
    exact div_nonneg (hF q) (Nat.cast_nonneg q)
  have hr : 0 < Real.log x / Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  calc
    _ = Real.exp (δ * Real.log (Real.log x / Real.log 2) - E0) := by
      rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Sol1247Density
