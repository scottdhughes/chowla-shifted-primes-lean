import OmegaSDExtractionCore

open Complex MeasureTheory Filter
open scoped Topology
namespace OmegaSDExtractionError
open OmegaSDExtractionCore

theorem logpower_main (X L : ℝ) (hL : 0 < L) (z g : ℂ) :
    (X : ℂ) * (L : ℂ) ^ (z - 1) * (z * g) =
      ((X / L : ℝ) : ℂ) * (z * (g * Complex.exp ((Real.log L : ℂ) * z))) := by
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hL
  rw [Complex.cpow_def_of_ne_zero hLC, ← Complex.ofReal_log hL.le]
  rw [mul_sub, mul_one, Complex.exp_sub, ← Complex.ofReal_exp]
  rw [Real.exp_log hL]
  push_cast
  ring

theorem real_logpower (L y r : ℝ) (hL : 0 < L) (hy : y = Real.log L) (n : ℕ)
    (hry : r * y = n) : L ^ (r - 2) = Real.exp n / L ^ (2 : ℕ) := by
  rw [Real.rpow_sub hL, Real.rpow_two]
  congr 1
  rw [Real.rpow_def_of_pos hL]
  congr 1
  rw [← hy, mul_comm, hry]

theorem error_fourier (r : ℝ) (hr : 0 < r) (k : ℕ) (P F : ℂ → ℂ)
    (CE X L : ℝ) (hCE : 0 ≤ CE) (hX : 0 ≤ X) (hL : 1 ≤ L)
    (hE : ∀ z : ℂ, ‖z‖ ≤ r → ‖P z - F z‖ ≤ CE * X * L ^ (z.re - 2)) :
    ‖fourier r k (fun z => P z - F z)‖ ≤ CE * X * L ^ (r - 2) / r ^ k := by
  apply fourier_bound r hr k
  intro t
  have hzc : ‖circle r t‖ ≤ r := (norm_circle r t hr.le).le
  have hre : (circle r t).re ≤ r := (Complex.re_le_norm _).trans hzc
  exact (hE (circle r t) hzc).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (sub_le_sub_right hre 2))
      (mul_nonneg hCE hX))

theorem large_X : ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    0 < X ∧ 1 ≤ Real.log X ∧ 0 < Real.log (Real.log X) ∧
      Real.log (Real.log X) ^ (3 : ℕ) ≤ Real.log X := by
  have he : ∀ᶠ y : ℝ in atTop, y ^ (3 : ℕ) ≤ Real.exp y := by
    have h := (isLittleO_pow_exp_pos_mul_atTop 3 (b := (1 : ℝ)) (by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with y hy hy0
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0 _), abs_of_nonneg hy0,
      abs_of_pos (Real.exp_pos y)] using hy
  have hy : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h : ∀ᶠ X : ℝ in atTop,
      0 < X ∧ 1 ≤ Real.log X ∧ 0 < Real.log (Real.log X) ∧
        Real.log (Real.log X) ^ (3 : ℕ) ≤ Real.log X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hy.eventually_gt_atTop 0, hy.eventually he] with X hX hL hY hE
    exact ⟨hX, hL, hY, hE.trans_eq (Real.exp_log (by linarith))⟩
  exact eventually_atTop.mp h

theorem log_error_small (L y : ℝ) (hL : 0 < L) (hy : 0 < y) (hc : y ^ 3 ≤ L)
    (k : ℕ) (hk : 1 ≤ k) : y / L ≤ (k : ℝ) / y ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_div_iff₀ hL (sq_pos_of_pos hy)).mpr
  calc
    y * y ^ 2 = y ^ 3 := by ring
    _ ≤ L := hc
    _ ≤ (k : ℝ) * L := by nlinarith
end OmegaSDExtractionError
