import Mathlib

open Real MeasureTheory Complex
open scoped Interval

namespace OmegaSDExtract1582

theorem integral_integer_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [ite_eq_right hm]
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hfun : (fun t : ℝ => Complex.exp ((m : ℂ) * t * Complex.I)) =
        (fun t : ℝ => Complex.exp (((m : ℂ) * Complex.I) * t)) := by
      ext t
      congr 1
      ring
    rw [hfun, integral_exp_mul_complex (mul_ne_zero hmC Complex.I_ne_zero)]
    have hend : ((m : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hend, Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem integral_circle_zpow (r : ℝ) (m : ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ m) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  simp_rw [mul_zpow, ← Complex.exp_int_mul]
  have hfun : (fun t : ℝ => (r : ℂ) ^ m *
      Complex.exp ((m : ℂ) * ((t : ℂ) * Complex.I))) =
      (fun t : ℝ => (r : ℂ) ^ m * Complex.exp ((m : ℂ) * t * Complex.I)) := by
    ext t
    rw [mul_assoc]
  rw [hfun, intervalIntegral.integral_const_mul, integral_integer_mode]
  split_ifs with hm <;> simp_all

theorem continuous_circle_zpow (r : ℝ) (hr : r ≠ 0) (m : ℤ) :
    Continuous (fun t : ℝ => ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ m) := by
  apply Continuous.zpow₀
  · fun_prop
  · intro t
    exact Or.inl (mul_ne_zero (by exact_mod_cast hr) (Complex.exp_ne_zero _))

theorem integral_circle_monomial (r : ℝ) (hr : r ≠ 0) (j k : ℕ) (c : ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi,
      c * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ j *
        ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(k : ℤ))) =
      if j = k then c * (2 * Real.pi : ℂ) else 0 := by
  have hfun : (fun t : ℝ => c * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ j *
        ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(k : ℤ))) =
      (fun t : ℝ => c * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^
        ((j : ℤ) - (k : ℤ))) := by
    ext t
    rw [sub_eq_add_neg, zpow_add₀ (mul_ne_zero (by exact_mod_cast hr) (Complex.exp_ne_zero _)),
      zpow_natCast, mul_assoc]
  rw [hfun, intervalIntegral.integral_const_mul, integral_circle_zpow]
  by_cases h : j = k
  · simp [h]
  · have h' : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    simp [h, h']

theorem polynomial_coefficient_integral (P : Polynomial ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    P.coeff k = (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (0 : ℝ)..2 * Real.pi,
        P.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
          ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(k : ℤ))) := by
  classical
  have hev (z : ℂ) : P.eval z =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * z ^ j := by
    exact Polynomial.eval_eq_sum_range z
  simp_rw [hev, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_circle_monomial r (ne_of_gt hr)]
    by_cases hk : k < P.natDegree + 1
    · simp [Finset.mem_range, hk]
      field_simp
    · have hzero : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [Finset.mem_range, hk, hzero]
  · intro j hj
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul ((by fun_prop : Continuous
      (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).pow j)).mul
        (continuous_circle_zpow r (ne_of_gt hr) (-(k : ℤ)))


theorem polynomial_coefficient_fourier (P : Polynomial ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    P.coeff k = (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (0 : ℝ)..2 * Real.pi,
        P.eval ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
          (r : ℂ) ^ (-(k : ℤ)) * Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))) := by
  rw [polynomial_coefficient_integral P r hr k]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [mul_zpow, ← Complex.exp_int_mul]
  push_cast
  simp only [neg_mul, mul_assoc]

theorem norm_circle (r : ℝ) (hr : 0 ≤ r) (t : ℝ) :
    ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = r := by
  simp [Complex.norm_exp, Complex.mul_re, abs_of_nonneg hr]

theorem exponential_circle_coefficient (y : ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp (y * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
          ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(k : ℤ))) =
      y ^ k / (k.factorial : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun j t => (y ^ j / (j.factorial : ℂ)) *
    ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ j *
      ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(k : ℤ))
  have hcont (j : ℕ) : Continuous (F j) := by
    exact (continuous_const.mul ((by fun_prop : Continuous
      (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).pow j)).mul
        (continuous_circle_zpow r (ne_of_gt hr) (-(k : ℤ)))
  have hnorm (j : ℕ) (t : ℝ) : ‖F j t‖ =
      ((‖y‖ * r) ^ j / (j.factorial : ℝ)) * (r ^ k)⁻¹ := by
    simp only [F, norm_mul, norm_div, norm_pow, norm_circle r hr.le,
      zpow_neg, zpow_natCast, norm_inv, Complex.norm_natCast]
    rw [mul_pow]
    ring
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume) (F := F)
    (f := fun t => Complex.exp (y * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
      ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(k : ℤ)))
    (fun j _ => ((‖y‖ * r) ^ j / (j.factorial : ℝ)) * (r ^ k)⁻¹)
    (fun j => (hcont j).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall (fun t _ => (hnorm j t).le))
    (Filter.Eventually.of_forall (fun _ _ =>
      (Real.summable_pow_div_factorial (‖y‖ * r)).mul_right ((r ^ k)⁻¹)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t _ => by
      have h := (NormedSpace.expSeries_div_hasSum_exp
        (y * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))).mul_right
          (((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(k : ℤ)))
      convert h using 1
      · ext j
        simp only [F, mul_pow]
        ring
      · rw [Complex.exp_eq_exp_ℂ]))
  have hi (j : ℕ) : (∫ t in (0 : ℝ)..2 * Real.pi, F j t) =
      if j = k then (y ^ k / (k.factorial : ℂ)) * (2 * Real.pi : ℂ) else 0 := by
    dsimp only [F]
    rw [integral_circle_monomial r (ne_of_gt hr)]
    split_ifs with h
    · subst j; rfl
    · rfl
  simp_rw [hi] at hsum
  have heq := hsum.tsum_eq.symm
  simp only [tsum_ite_eq] at heq
  rw [heq]
  field_simp

theorem exponential_first_integral (y r : ℝ) (hr : 0 < r) (k : ℕ) (hk : 1 ≤ k) :
    (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((y : ℂ) * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
          ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (1 - (k : ℤ))) =
      (y : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ) := by
  have he : (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) := by omega
  rw [he]
  exact exponential_circle_coefficient (y : ℂ) r hr (k - 1)

theorem exponential_second_integral (y r : ℝ) (hr : 0 < r) (k : ℕ) (hk : 2 ≤ k) :
    (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((y : ℂ) * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
          ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (2 - (k : ℤ))) =
      (y : ℂ) ^ (k - 2) / ((k - 2).factorial : ℂ) := by
  have he : (2 : ℤ) - (k : ℤ) = -((k - 2 : ℕ) : ℤ) := by omega
  rw [he]
  exact exponential_circle_coefficient (y : ℂ) r hr (k - 2)


theorem exponential_extra_factor_integral (y r : ℝ) (hr : 0 < r) (k : ℕ) (hk : 2 ≤ k) :
    (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((y : ℂ) * ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) *
          ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (1 - (k : ℤ)) *
            ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      (y : ℂ) ^ (k - 2) / ((k - 2).factorial : ℂ) := by
  rw [← exponential_second_integral y r hr k hk]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have hz : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ne_of_gt hr) (Complex.exp_ne_zero _)
  rw [show (2 : ℤ) - (k : ℤ) = (1 - (k : ℤ)) + 1 by omega, zpow_add₀ hz, zpow_one]
  ring

end OmegaSDExtract1582
