import TauTools1247
import DensityTools1247
import RecipAbs1218

namespace Sol1247Density
open Finset

theorem densityDC : WPlan.DensityDC := by
  obtain ⟨D, hD⟩ := Opus1218S2.recipAbs
  refine ⟨D, (abs_nonneg _).trans (hD 2 le_rfl), ?_⟩
  intro C x _ y y' hy hyy' _
  have hy' : 2 ≤ y' := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hly' : 0 < Real.log y' := Real.log_pos (by linarith)
  have h1 := abs_le.mp (hD y hy)
  have h2 := abs_le.mp (hD y' hy')
  have hs := prime_sum_split (fun _ => (1 : ℝ)) y y' (by linarith) hyy'.le
  have hb : Real.log (Real.log y' / Real.log y) - 2*D ≤
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), 1 / (q : ℝ) := by
    rw [Real.log_div hly'.ne' hly.ne']
    linarith
  calc
    _ = (C : ℝ) * (Real.log (Real.log y' / Real.log y) - 2*D) := by ring
    _ ≤ (C : ℝ) * ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter
        (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), 1 / (q : ℝ) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      dsimp only
      rw [Sol1247DC.tau_prime C q (mem_filter.mp hq).2.1]
      ring

end Sol1247Density
