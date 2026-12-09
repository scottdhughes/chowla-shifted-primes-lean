import OmegaSDExtractionAffine

open Complex MeasureTheory
open scoped Interval
namespace OmegaSDExtractionRemainder
open OmegaSDExtractionCore OmegaSDExtractionAffine

theorem circle_re (r t : ℝ) : (circle r t).re = r * Real.cos t := by
  simp [circle, Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re]

theorem circle_distance (r t : ℝ) : ‖circle r t - (r : ℂ)‖ ^ 2 =
    2 * r ^ 2 * (1 - Real.cos t) := by
  rw [Complex.sq_norm, Complex.normSq_sub]
  have hn : Complex.normSq (circle r t) = r ^ 2 := by
    rw [circle, Complex.normSq_mul]
    simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_re]
  rw [hn]
  simp [circle_re, Complex.mul_re, Complex.normSq_ofReal]
  ring

theorem norm_exp_circle (y r t : ℝ) :
    ‖Complex.exp ((y : ℂ) * circle r t)‖ = Real.exp (y * r * Real.cos t) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re, circle_re, mul_assoc]

theorem laplace_period (n : ℕ) :
    (∫ t in (0 : ℝ)..2 * Real.pi, 2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t)) =
      ∫ t in (-Real.pi)..Real.pi, 2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t) := by
  have hp : Function.Periodic (fun t : ℝ =>
      2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t)) (2 * Real.pi) := by
    intro t
    simp only [Real.cos_add_two_pi]
  simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hp.intervalIntegral_add_eq 0 (-Real.pi)

theorem continuous_on_circle (G : ℂ → ℂ) (R1 r : ℝ) (hr : 0 ≤ r) (hrr : r < R1)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R1)) :
    Continuous (fun t => G (circle r t)) := by
  apply hG.continuousOn.comp_continuous (continuous_circle r)
  intro t
  simpa [Metric.mem_ball, dist_zero_right, norm_circle r t hr] using hrr

theorem remainder_integral_bound (hTaylor : OmegaSDPlan.Taylor2)
    (R R1 S2 y r : ℝ) (hR : 0 < R) (hRR : R < R1) (hr : 0 < r) (hrR : r ≤ R)
    (n : ℕ) (hry : r * y = n) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ R → ‖deriv (deriv G) z‖ ≤ S2) :
    ‖∫ t in (0 : ℝ)..2 * Real.pi,
      (G (circle r t) - G r - deriv G r * (circle r t - r)) *
        Complex.exp ((y : ℂ) * circle r t) * mode n t‖ ≤
      S2 * r ^ 2 * (∫ t in (-Real.pi)..Real.pi,
        2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t)) := by
  have hrn : ‖(r : ℂ)‖ ≤ R := by simpa [abs_of_pos hr] using hrR
  have hb (t : ℝ) :
      ‖(G (circle r t) - G r - deriv G r * (circle r t - r)) *
        Complex.exp ((y : ℂ) * circle r t) * mode n t‖ ≤
      S2 * r ^ 2 * (2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t)) := by
    rw [norm_mul, norm_mode, mul_one, norm_mul, norm_exp_circle,
      (show y * r = (n : ℝ) from (mul_comm y r).trans hry)]
    have h := hTaylor R R1 S2 hR hRR G hG hB (circle r t) r
      (by rw [norm_circle r t hr.le]; exact hrR) hrn
    rw [circle_distance] at h
    calc
      _ ≤ (S2 * (2 * r ^ 2 * (1 - Real.cos t))) * Real.exp ((n : ℝ) * Real.cos t) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (a := (0 : ℝ)) (b := 2 * Real.pi) (by positivity)
    (Filter.Eventually.of_forall (fun t _ => hb t))
    (show IntervalIntegrable (fun t => S2 * r ^ 2 *
      (2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t))) volume 0 (2 * Real.pi) from
        (by apply Continuous.intervalIntegrable; fun_prop))
  rw [intervalIntegral.integral_const_mul, laplace_period] at hi
  exact hi

theorem saddle_remainder (hExp : OmegaSDPlan.ExpSeries) (hTaylor : OmegaSDPlan.Taylor2)
    (R R1 S2 y r CL : ℝ) (hR : 0 < R) (hRR : R < R1) (hy : 0 < y)
    (hr : 0 < r) (hrR : r ≤ R) (n : ℕ) (hn : 1 ≤ n) (hry : r * y = n)
    (hLap : ∀ m : ℕ, 1 ≤ m →
      (∫ t in (-Real.pi)..Real.pi, 2 * (1 - Real.cos t) * Real.exp ((m : ℝ) * Real.cos t)) ≤
        CL * Real.exp m / (m : ℝ) ^ ((3 : ℝ) / 2))
    (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (Metric.ball 0 R1))
    (hB : ∀ z : ℂ, ‖z‖ ≤ R → ‖deriv (deriv G) z‖ ≤ S2) :
    ‖fourier r n (fun z => G z * Complex.exp ((y : ℂ) * z)) -
      G r * ((y : ℂ) ^ n / (n.factorial : ℂ))‖ ≤
      (S2 * CL / (2 * Real.pi)) *
        (r ^ 2 * Real.exp n / (r ^ n * (n : ℝ) ^ ((3 : ℝ) / 2))) := by
  have hS : 0 ≤ S2 := (norm_nonneg _).trans (hB 0 (by simpa using hR.le))
  have hgc := continuous_on_circle G R1 r hr.le (hrR.trans_lt hRR) hG
  have hec : Continuous (fun t => Complex.exp ((y : ℂ) * circle r t)) := by
    unfold circle; fun_prop
  have hac : Continuous (fun t => (G (r : ℂ) + deriv G r * (circle r t - r)) *
      Complex.exp ((y : ℂ) * circle r t)) :=
    (continuous_const.add (continuous_const.mul ((continuous_circle r).sub continuous_const))).mul hec
  rw [← affine_exp hExp y r hy hr n hn hry (G r) (deriv G r),
    ← fourier_sub r n _ _ (hgc.mul hec) hac]
  have hf : (fun z : ℂ => G z * Complex.exp ((y : ℂ) * z) -
      (G r + deriv G r * (z - r)) * Complex.exp ((y : ℂ) * z)) =
      (fun z : ℂ => (G z - G r - deriv G r * (z - r)) * Complex.exp ((y : ℂ) * z)) := by
    ext z; ring
  rw [hf]
  have hb := remainder_integral_bound hTaylor R R1 S2 y r hR hRR hr hrR n hry G hG hB
  have hden : 0 ≤ (2 * Real.pi * r ^ n)⁻¹ := by positivity
  calc
    _ = (2 * Real.pi * r ^ n)⁻¹ *
        ‖∫ t in (0 : ℝ)..2 * Real.pi,
          (G (circle r t) - G r - deriv G r * (circle r t - r)) *
            Complex.exp ((y : ℂ) * circle r t) * mode n t‖ := by
      simp [OmegaSDExtractionCore.fourier, norm_pow, norm_inv, abs_of_pos hr, abs_of_pos Real.pi_pos]
    _ ≤ (2 * Real.pi * r ^ n)⁻¹ * (S2 * r ^ 2 *
      (∫ t in (-Real.pi)..Real.pi, 2 * (1 - Real.cos t) * Real.exp ((n : ℝ) * Real.cos t))) :=
        mul_le_mul_of_nonneg_left hb hden
    _ ≤ (2 * Real.pi * r ^ n)⁻¹ * (S2 * r ^ 2 *
      (CL * Real.exp n / (n : ℝ) ^ ((3 : ℝ) / 2))) := by
        gcongr
        exact hLap n hn
    _ = _ := by ring

end OmegaSDExtractionRemainder
