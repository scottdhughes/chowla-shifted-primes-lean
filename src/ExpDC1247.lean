import TauTools1247
import RecipAbs1218

namespace Sol1247Density
open Finset

theorem expDC : WPlan.ExpDC := by
  obtain ⟨D, hD⟩ := Opus1218S2.recipAbs
  refine ⟨D, fun C x hx => ?_⟩
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hs : (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ)) =
      (C : ℝ) * ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, 1 / (q : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [Sol1247DC.tau_prime C q (mem_filter.mp hq).2]
    ring
  rw [hs]
  calc
    _ ≤ Real.exp ((C : ℝ) * (Real.log (Real.log x) + D)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hD x hx)).2])
        (Nat.cast_nonneg C)
    _ = _ := by
      rw [Real.rpow_def_of_pos hlx, ← Real.exp_add]
      congr 1
      ring

end Sol1247Density
