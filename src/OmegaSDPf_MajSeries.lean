import Mathlib
import OmegaSDDefs
import OmegaSDPlan

/-!
# Proof of `OmegaSDPlan.MajSeries` (node n47)

Route: `a(n) = (R1)_n / n!` are the coefficients of `(1 - t)^(-R1)` (binomial series,
`Real.one_add_rpow_hasFPowerSeriesOnBall_zero` at `-t`, with `Ring.choose (-R1) n = (-1)^n a(n)`).
The Cauchy product with the geometric series `∑ (R1 t)^n` has coefficients
`c_j t^j` with `c_j = ∑_{i ≤ j} R1^i a(j - i)`, and sum `(1 - t)^(-R1) (1 - R1 t)⁻¹`.
All terms are `≥ 0`, so each term is at most the sum. Take `t = 1/ρ`:
`c_j ≤ K ρ^j` with `K = (1 - 1/ρ)^(-R1) (1 - R1/ρ)⁻¹`.
-/

namespace OmegaSDPf_MajSeries

open Finset

/-- `a(R, n) = (R)_n / n!`, the coefficient of `t^n` in `(1 - t)^(-R)`. -/
noncomputable def coef (R : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval R / (n.factorial : ℝ)

theorem coef_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : 0 ≤ coef R n := by
  unfold coef
  apply div_nonneg _ (Nat.cast_nonneg _)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

theorem multichoose_eq_coef (R : ℝ) (n : ℕ) : Ring.multichoose R n = coef R n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer R n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold coef
  rw [← h]
  field_simp

theorem choose_neg_eq_coef (R : ℝ) (n : ℕ) :
    Ring.choose (-R) n = (-1 : ℝ) ^ n * coef R n := by
  rw [Ring.choose_neg', Units.smul_def, multichoose_eq_coef]
  simp only [zsmul_eq_mul, Int.cast_negOnePow_natCast]

theorem coef_hasSum (R : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => coef R n * t ^ n) ((1 - t) ^ (-R)) := by
  have hm : -t ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, abs_of_nonneg ht] using ht1
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -R)).hasSum_sub hm
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, choose_neg_eq_coef] at h
  convert h using 1
  · ext n
    have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      coef R n * t ^ n = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * coef R n * t ^ n := by
        rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ n * coef R n * ((-1 : ℝ) ^ n * t ^ n) := by ring
      _ = (-1 : ℝ) ^ n * coef R n * (-t) ^ n := by
        rw [← mul_pow, neg_one_mul]

/-- `c(R, j) = ∑_{i ≤ j} R^i a(R, j - i)`. -/
noncomputable def cMaj (R : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), R ^ i * coef R (j - i)

theorem cMaj_nonneg {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : 0 ≤ cMaj R j :=
  sum_nonneg (fun i _ => mul_nonneg (pow_nonneg hR _) (coef_nonneg hR _))

theorem cMaj_hasSum {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) (ht1 : t < 1) (hRt : R * t < 1) :
    HasSum (fun j : ℕ => cMaj R j * t ^ j) ((1 - R * t)⁻¹ * (1 - t) ^ (-R)) := by
  have hf : HasSum (fun n : ℕ => (R * t) ^ n) (1 - R * t)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR ht)]
      exact hRt)
  have hg : HasSum (fun n : ℕ => coef R n * t ^ n) ((1 - t) ^ (-R)) := coef_hasSum R ht ht1
  have hp := hasSum_sum_range_mul_of_summable_norm
    (f := fun n : ℕ => (R * t) ^ n) (g := fun n : ℕ => coef R n * t ^ n)
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable)
  rw [hf.tsum_eq, hg.tsum_eq] at hp
  convert hp using 1
  ext j
  rw [cMaj, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hij : i + (j - i) = j := by
    have := mem_range.mp hi
    omega
  calc
    R ^ i * coef R (j - i) * t ^ j = R ^ i * coef R (j - i) * t ^ (i + (j - i)) := by
      rw [hij]
    _ = (R * t) ^ i * (coef R (j - i) * t ^ (j - i)) := by
      rw [pow_add, mul_pow]
      ring

theorem main : OmegaSDPlan.MajSeries := by
  intro R1 ρ hR1 hR1ρ hρ
  have hp : 0 < ρ := by linarith
  have ht : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hp.le
  have ht1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hRt : R1 * ρ⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hp]
    exact hR1ρ
  have hs := cMaj_hasSum hR1 ht ht1 hRt
  refine ⟨(1 - R1 * ρ⁻¹)⁻¹ * (1 - ρ⁻¹) ^ (-R1), fun j => ?_⟩
  have hb : cMaj R1 j * ρ⁻¹ ^ j ≤ (1 - R1 * ρ⁻¹)⁻¹ * (1 - ρ⁻¹) ^ (-R1) := by
    have h0 := le_hasSum hs j (fun n _ => mul_nonneg (cMaj_nonneg hR1 n) (pow_nonneg ht n))
    exact h0
  have hpow : 0 < ρ ^ j := pow_pos hp j
  have hinv : ρ⁻¹ ^ j * ρ ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]
  have hc : cMaj R1 j = cMaj R1 j * ρ⁻¹ ^ j * ρ ^ j := by
    rw [mul_assoc, hinv, mul_one]
  show cMaj R1 j ≤ _
  rw [hc]
  exact mul_le_mul_of_nonneg_right hb hpow.le

end OmegaSDPf_MajSeries
