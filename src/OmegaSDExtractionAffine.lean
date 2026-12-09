import OmegaSDExtractionCore

open Complex MeasureTheory
namespace OmegaSDExtractionAffine
open OmegaSDExtractionCore

theorem exp_z_coefficient (hExp : OmegaSDPlan.ExpSeries) (y r : ℝ) (hr : 0 < r)
    (n : ℕ) (hn : 1 ≤ n) :
    fourier r n (fun z => z * Complex.exp ((y : ℂ) * z)) =
      (y : ℂ) ^ (n - 1) / ((n - 1).factorial : ℂ) := by
  have hn' : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn']
  rw [fourier_shift r hr, exp_coefficient hExp y r hr]

theorem linear_cancellation (y r : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hry : r * y = n) :
    (y : ℂ) ^ (n - 1) / ((n - 1).factorial : ℂ) -
      (r : ℂ) * ((y : ℂ) ^ n / (n.factorial : ℂ)) = 0 := by
  have hn' : n = (n - 1) + 1 := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfac : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    conv_lhs => rw [hn', Nat.factorial_succ]
    push_cast
    congr 1
    exact_mod_cast hn'.symm
  have hp : (y : ℂ) ^ n = (y : ℂ) ^ (n - 1) * (y : ℂ) := by
    conv_lhs => rw [hn', pow_succ]
  have hryC : (r : ℂ) * (y : ℂ) = (n : ℂ) := by exact_mod_cast hry
  rw [hfac, hp]
  have hfC : ((n - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
  field_simp [hnC, hfC]
  linear_combination -((y : ℂ) ^ (n - 1)) * hryC

theorem affine_exp (hExp : OmegaSDPlan.ExpSeries) (y r : ℝ) (_hy : 0 < y)
    (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) (hry : r * y = n) (A B : ℂ) :
    fourier r n (fun z => (A + B * (z - r)) * Complex.exp ((y : ℂ) * z)) =
      A * ((y : ℂ) ^ n / (n.factorial : ℂ)) := by
  have hc : Continuous (fun t => Complex.exp ((y : ℂ) * circle r t)) := by
    unfold circle; fun_prop
  have hzc : Continuous (fun t => circle r t * Complex.exp ((y : ℂ) * circle r t)) :=
    (continuous_circle r).mul hc
  have hf : (fun z : ℂ => (A + B * (z - r)) * Complex.exp ((y : ℂ) * z)) =
      (fun z : ℂ => A * Complex.exp ((y : ℂ) * z) +
        B * (z * Complex.exp ((y : ℂ) * z)) -
          (B * (r : ℂ)) * Complex.exp ((y : ℂ) * z)) := by
    ext z; ring
  rw [hf]
  rw [fourier_sub r n
    (fun z => A * Complex.exp ((y : ℂ) * z) + B * (z * Complex.exp ((y : ℂ) * z)))
    (fun z => (B * (r : ℂ)) * Complex.exp ((y : ℂ) * z))
    ((continuous_const.mul hc).add (continuous_const.mul hzc))
    (continuous_const.mul hc)]
  rw [fourier_add r n (fun z => A * Complex.exp ((y : ℂ) * z))
    (fun z => B * (z * Complex.exp ((y : ℂ) * z)))
    (continuous_const.mul hc) (continuous_const.mul hzc)]
  simp_rw [fourier_const_mul]
  rw [exp_coefficient hExp y r hr, exp_z_coefficient hExp y r hr n hn]
  have h := linear_cancellation y r n hn hry
  linear_combination B * h

theorem saddle_affine (hExp : OmegaSDPlan.ExpSeries) (y r : ℝ) (hy : 0 < y)
    (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) (hry : r * y = n) (A B : ℂ) :
    fourier r (n + 1) (fun z => z * ((A + B * (z - r)) * Complex.exp ((y : ℂ) * z))) =
      A * ((y : ℂ) ^ n / (n.factorial : ℂ)) := by
  rw [fourier_shift r hr, affine_exp hExp y r hy hr n hn hry]
end OmegaSDExtractionAffine
