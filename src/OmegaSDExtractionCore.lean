import OmegaSDPlan

open Complex MeasureTheory
open scoped Interval
namespace OmegaSDExtractionCore

noncomputable def circle (r t : ℝ) : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
noncomputable def mode (k : ℕ) (t : ℝ) : ℂ := Complex.exp (-((k : ℂ) * t * Complex.I))
noncomputable def fourier (r : ℝ) (k : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * (r : ℂ) ^ k)⁻¹ *
    ∫ t in (0 : ℝ)..2 * Real.pi, f (circle r t) * mode k t

theorem norm_circle (r t : ℝ) (hr : 0 ≤ r) : ‖circle r t‖ = r := by
  simp [circle, Complex.norm_exp, Complex.mul_re, abs_of_nonneg hr]

theorem norm_mode (k : ℕ) (t : ℝ) : ‖mode k t‖ = 1 := by
  simp [mode, Complex.norm_exp, Complex.mul_re]

theorem continuous_circle (r : ℝ) : Continuous (circle r) := by unfold circle; fun_prop

theorem continuous_mode (k : ℕ) : Continuous (mode k) := by unfold mode; fun_prop

theorem coefficient (hOrth : OmegaSDPlan.Orth) (S : Finset ℕ) (c : ℕ → ℂ)
    (e : ℕ → ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    fourier r k (fun z => ∑ N ∈ S, c N * z ^ e N) =
      ∑ N ∈ S.filter (fun N => e N = k), c N := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  unfold fourier circle mode
  rw [hOrth S c e r k]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem exp_coefficient (hExp : OmegaSDPlan.ExpSeries) (y r : ℝ) (hr : 0 < r)
    (k : ℕ) : fourier r k (fun z => Complex.exp ((y : ℂ) * z)) =
      (y : ℂ) ^ k / (k.factorial : ℂ) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold fourier circle mode
  simp_rw [← mul_assoc (y : ℂ)]
  rw [hExp ((y : ℂ) * (r : ℂ)) k, mul_pow]
  field_simp

theorem fourier_const_mul (r : ℝ) (k : ℕ) (c : ℂ) (f : ℂ → ℂ) :
    fourier r k (fun z => c * f z) = c * fourier r k f := by
  unfold fourier
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem fourier_add (r : ℝ) (k : ℕ) (f g : ℂ → ℂ)
    (hf : Continuous (fun t => f (circle r t)))
    (hg : Continuous (fun t => g (circle r t))) :
    fourier r k (fun z => f z + g z) = fourier r k f + fourier r k g := by
  unfold fourier
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add (f := fun t => f (circle r t) * mode k t)
    (g := fun t => g (circle r t) * mode k t) ((hf.mul (continuous_mode k)).intervalIntegrable _ _)
    ((hg.mul (continuous_mode k)).intervalIntegrable _ _), mul_add]

theorem fourier_sub (r : ℝ) (k : ℕ) (f g : ℂ → ℂ)
    (hf : Continuous (fun t => f (circle r t)))
    (hg : Continuous (fun t => g (circle r t))) :
    fourier r k (fun z => f z - g z) = fourier r k f - fourier r k g := by
  unfold fourier
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun t => f (circle r t) * mode k t)
    (g := fun t => g (circle r t) * mode k t) ((hf.mul (continuous_mode k)).intervalIntegrable _ _)
    ((hg.mul (continuous_mode k)).intervalIntegrable _ _), mul_sub]

theorem fourier_bound (r : ℝ) (hr : 0 < r) (k : ℕ) (f : ℂ → ℂ) (B : ℝ)
    (hB : ∀ t : ℝ, ‖f (circle r t)‖ ≤ B) : ‖fourier r k f‖ ≤ B / r ^ k := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun t => f (circle r t) * mode k t)
    (fun t _ => by simpa [norm_mul, norm_mode] using hB t)
  rw [sub_zero, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)] at hi
  have hden : 0 < 2 * Real.pi * r ^ k := by positivity
  calc
    ‖fourier r k f‖ = (2 * Real.pi * r ^ k)⁻¹ *
        ‖∫ t in (0 : ℝ)..2 * Real.pi, f (circle r t) * mode k t‖ := by
      simp [fourier, norm_pow, norm_inv,
        abs_of_pos hr, abs_of_pos Real.pi_pos]
    _ ≤ (2 * Real.pi * r ^ k)⁻¹ * (B * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hden.le)
    _ = B / r ^ k := by field_simp


theorem circle_mode_succ (r t : ℝ) (k : ℕ) :
    circle r t * mode (k + 1) t = (r : ℂ) * mode k t := by
  unfold circle mode
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem fourier_shift (r : ℝ) (hr : 0 < r) (k : ℕ) (f : ℂ → ℂ) :
    fourier r (k + 1) (fun z => z * f z) = fourier r k f := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold fourier
  have hf : (fun t => circle r t * f (circle r t) * mode (k + 1) t) =
      (fun t => (r : ℂ) * (f (circle r t) * mode k t)) := by
    ext t
    calc
      _ = f (circle r t) * (circle r t * mode (k + 1) t) := by ring
      _ = _ := by rw [circle_mode_succ]; ring
  rw [hf, intervalIntegral.integral_const_mul, pow_succ]
  field_simp

end OmegaSDExtractionCore
