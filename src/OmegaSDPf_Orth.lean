import OmegaSDPlan
import Orthog1582
open Complex MeasureTheory
namespace OmegaSDPf_Orth

theorem monomial (r : ℝ) (j k : ℕ) (c : ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      c * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ j *
        Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))) =
      if j = k then 2 * (Real.pi : ℂ) * (r : ℂ) ^ k * c else 0 := by
  have hf : (fun t : ℝ => c * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ j *
      Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))) =
      (fun t : ℝ => (c * (r : ℂ) ^ j) *
        Complex.exp ((((j : ℤ) - (k : ℤ)) : ℂ) * t * Complex.I)) := by
    ext t
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [show ((j : ℂ) - k) * t * Complex.I =
      (j : ℂ) * ((t : ℂ) * Complex.I) + -((k : ℂ) * t * Complex.I) by ring,
      Complex.exp_add]
    ring
  rw [hf, intervalIntegral.integral_const_mul]
  have hi := OmegaSDExtract1582.integral_integer_mode ((j : ℤ) - k)
  push_cast at hi
  push_cast
  rw [hi]
  by_cases h : j = k
  · subst j; simp; ring
  · have h' : (j : ℤ) - k ≠ 0 := by omega
    simp [h, h']

theorem main : OmegaSDPlan.Orth := by
  intro S c e r k
  classical
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [monomial]
    rw [Finset.sum_filter]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  · intro n hn
    apply Continuous.intervalIntegrable
    fun_prop
end OmegaSDPf_Orth
