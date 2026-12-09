import ArithCore1590

namespace OmegaSD1590

open Finset OmegaSD OmegaSDPlan

theorem dzPP_prod (z : ℂ) (j : ℕ) :
    dzPP z j = ∏ k ∈ range j, (z + (k : ℂ)) / ((k + 1 : ℕ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ← ih]
    simp only [dzPP, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ]
    push_cast
    have hf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    field_simp
    <;> ring

/-- Real nonnegative prime-power majorant, with a product independent of the prime. -/
noncomputable def rPP (R : ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ range j, (R + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)

theorem rPP_nonneg {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : 0 ≤ rPP R j := by
  apply prod_nonneg
  intro k hk
  positivity

@[simp] theorem rPP_zero_index (R : ℝ) : rPP R 0 = 1 := by simp [rPP]
@[simp] theorem rPP_one_index (R : ℝ) : rPP R 1 = R := by simp [rPP]

theorem dzPP_ofReal (R : ℝ) (j : ℕ) : dzPP (R : ℂ) j = (rPP R j : ℂ) := by
  rw [dzPP_prod]
  simp [rPP]

theorem norm_dzPP_le {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (j : ℕ) :
    ‖dzPP z j‖ ≤ rPP R j := by
  rw [dzPP_prod, norm_prod, rPP]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro k hk
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    ‖z + (k : ℂ)‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_add_le _ _
    _ ≤ R + (k : ℝ) := by simpa using add_le_add_right hz (k : ℝ)

noncomputable def cMajor (R : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), R ^ i * rPP R (j - i)

theorem cMajor_nonneg {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : 0 ≤ cMajor R j := by
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (pow_nonneg hR _) (rPP_nonneg hR _)

theorem choose_neg_eq_rPP (R : ℝ) (j : ℕ) :
    Ring.choose (-R) j = (-1 : ℝ) ^ j * rPP R j := by
  apply Complex.ofReal_injective
  have h := choose_neg_eq (R : ℂ) j
  rw [dzPP_ofReal] at h
  simpa only [Complex.ofReal_choose, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one] using h

theorem rPP_hasSum (R : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℕ => rPP R j * t ^ j) ((1 - t) ^ (-R)) := by
  have hm : -t ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, abs_of_nonneg ht] using ht1
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -R)).hasSum_sub hm
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, choose_neg_eq_rPP] at h
  convert h using 1
  · ext j
    calc
      rPP R j * t ^ j = rPP R j * (((-1 : ℝ) * (-t)) ^ j) := by simp
      _ = (-1 : ℝ) ^ j * rPP R j * (-t) ^ j := by rw [mul_pow]; ring
set_option maxHeartbeats 800000 in

theorem rPP_eq_asc (R : ℝ) (j : ℕ) :
    rPP R j = (ascPochhammer ℝ j).eval R / (j.factorial : ℝ) := by
  induction j with
  | zero => simp [rPP]
  | succ j ih =>
    unfold rPP
    rw [prod_range_succ]
    change rPP R j * ((R + (j : ℝ)) / ((j + 1 : ℕ) : ℝ)) = _
    rw [ih, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

end OmegaSD1590
