import Mathlib

open Real MeasureTheory
open scoped Interval

namespace OmegaSDExtract1582

theorem cos_quadratic_upper (t : ℝ) (ht : |t| ≤ Real.pi) :
    Real.cos t ≤ 1 - 2 * t ^ 2 / Real.pi ^ 2 := by
  simpa [div_mul_eq_mul_div, mul_assoc] using Real.cos_le_one_sub_mul_cos_sq ht

theorem factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.zero_add,
    Nat.sub_add_cancel hn, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq] at h
  have hs : 0 < Real.sqrt (2 : ℝ) := by positivity
  have hd : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hmul := (div_le_iff₀ hd).mp h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hmul
  calc
    (n.factorial : ℝ) ≤ Real.exp 1 / Real.sqrt 2 *
        (Real.sqrt 2 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) := hmul
    _ = Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
      field_simp


theorem laplace_pointwise (n t : ℝ) (hn : 0 < n) (ht : |t| ≤ Real.pi) :
    2 * (1 - Real.cos t) * Real.exp (n * Real.cos t) ≤
      (Real.pi ^ 2 / n) * Real.exp n * Real.exp (-(n / Real.pi ^ 2) * t ^ 2) := by
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hb : 0 < n / Real.pi ^ 2 := div_pos hn hp
  have hc : 2 * (1 - Real.cos t) ≤ t ^ 2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have he : Real.exp (n * Real.cos t) ≤
      Real.exp n * Real.exp (-2 * (n / Real.pi ^ 2) * t ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (cos_quadratic_upper t ht) hn.le
    convert h using 1
    ring
  have hu : (n / Real.pi ^ 2) * t ^ 2 ≤
      Real.exp ((n / Real.pi ^ 2) * t ^ 2) := by
    linarith [Real.add_one_le_exp ((n / Real.pi ^ 2) * t ^ 2)]
  have hu' := mul_le_mul_of_nonneg_right hu
    (Real.exp_pos (-2 * (n / Real.pi ^ 2) * t ^ 2)).le
  rw [← Real.exp_add] at hu'
  have hid : (n / Real.pi ^ 2) * t ^ 2 + -2 * (n / Real.pi ^ 2) * t ^ 2 =
      -(n / Real.pi ^ 2) * t ^ 2 := by ring
  rw [hid] at hu'
  have hdecay : t ^ 2 * Real.exp (-2 * (n / Real.pi ^ 2) * t ^ 2) ≤
      (Real.pi ^ 2 / n) * Real.exp (-(n / Real.pi ^ 2) * t ^ 2) := by
    apply (mul_le_mul_iff_right₀ hb).mp
    convert hu' using 1 <;> field_simp
  calc
    _ ≤ t ^ 2 * Real.exp (n * Real.cos t) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ ≤ t ^ 2 * (Real.exp n * Real.exp (-2 * (n / Real.pi ^ 2) * t ^ 2)) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg t)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hdecay (Real.exp_pos n).le]

theorem laplace_bound_sqrt (n : ℝ) (hn : 0 < n) :
    (1 / (2 * Real.pi)) *
        (∫ t in -Real.pi..Real.pi, 2 * (1 - Real.cos t) * Real.exp (n * Real.cos t)) ≤
      (Real.pi ^ 2 * Real.sqrt Real.pi / 2) * Real.exp n / (n * Real.sqrt n) := by
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hb : 0 < n / Real.pi ^ 2 := div_pos hn hp
  have hbound := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos] :
      -Real.pi ≤ Real.pi)
    (by apply Continuous.intervalIntegrable; fun_prop :
      IntervalIntegrable (fun t => 2 * (1 - Real.cos t) * Real.exp (n * Real.cos t))
        volume (-Real.pi) Real.pi)
    (by apply Continuous.intervalIntegrable; fun_prop :
      IntervalIntegrable (fun t => (Real.pi ^ 2 / n) * Real.exp n *
        Real.exp (-(n / Real.pi ^ 2) * t ^ 2)) volume (-Real.pi) Real.pi)
    (fun t ht => laplace_pointwise n t hn (abs_le.mpr ht))
  have hfull : (∫ t in -Real.pi..Real.pi, Real.exp (-(n / Real.pi ^ 2) * t ^ 2)) ≤
      Real.sqrt (Real.pi / (n / Real.pi ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
      (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))).trans_eq (integral_gaussian _)
  rw [intervalIntegral.integral_const_mul] at hbound
  have hsqrt : Real.sqrt (Real.pi / (n / Real.pi ^ 2)) =
      Real.pi * Real.sqrt Real.pi / Real.sqrt n := by
    rw [div_div_eq_mul_div, Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [hsqrt] at hfull
  have hh := mul_le_mul_of_nonneg_left
    (hbound.trans (mul_le_mul_of_nonneg_left hfull (by positivity)))
      (by positivity : 0 ≤ 1 / (2 * Real.pi))
  convert hh using 1
  field_simp

theorem laplace_bound (n : ℝ) (hn : 0 < n) :
    (1 / (2 * Real.pi)) *
        (∫ t in -Real.pi..Real.pi, 2 * (1 - Real.cos t) * Real.exp (n * Real.cos t)) ≤
      (Real.pi ^ 2 * Real.sqrt Real.pi / 2) * Real.exp n * n ^ (-(3 / 2 : ℝ)) := by
  have hid : n ^ (-(3 / 2 : ℝ)) = (n * Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hn.le]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hid, ← div_eq_mul_inv]
  exact laplace_bound_sqrt n hn

end OmegaSDExtract1582
