import OmegaSDPlan
import Bounds1582
namespace OmegaSDPf_Laplace

theorem main : OmegaSDPlan.Laplace := by
  refine ⟨Real.pi ^ 3 * Real.sqrt Real.pi, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := OmegaSDExtract1582.laplace_bound (n : ℝ) hn0
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
  rw [Real.rpow_neg hn0.le] at h'
  have hc : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
  rw [← mul_assoc (2 * Real.pi) (1 / (2 * Real.pi)), hc, one_mul] at h'
  calc
    _ ≤ _ := h'
    _ = _ := by ring

end OmegaSDPf_Laplace
