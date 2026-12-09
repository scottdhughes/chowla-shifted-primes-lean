import OmegaSDPlan
import Orthog1582
namespace OmegaSDPf_ExpSeries

theorem main : OmegaSDPlan.ExpSeries := by
  intro c n
  have h := OmegaSDExtract1582.exponential_circle_coefficient c 1 (by norm_num) n
  have hf : (fun t : ℝ => Complex.exp (c * ((1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
      ((1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(n : ℤ))) =
      (fun t : ℝ => Complex.exp (c * Complex.exp ((t : ℂ) * Complex.I)) *
        Complex.exp (-((n : ℂ) * t * Complex.I))) := by
    ext t
    simp only [one_mul, ← Complex.exp_int_mul]
    push_cast
    simp only [neg_mul, mul_assoc]
  norm_num only [Complex.ofReal_one] at h
  rw [hf] at h
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  apply (mul_left_cancel₀ (inv_ne_zero hp))
  simpa [div_eq_mul_inv, mul_assoc, hp] using h
end OmegaSDPf_ExpSeries
