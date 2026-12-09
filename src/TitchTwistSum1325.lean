import TitchPlan
import OwnerTitch2

namespace TitchTwistSum1325
open Finset Titch Filter Topology

lemma term_deriv (n : ℕ) (u : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    iteratedDeriv n (fun z => LSeries.term u z m) s =
      (-1 : ℂ) ^ n * LSeries.term (LSeries.logMul^[n] u) s m := by
  induction n generalizing u s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun z => LSeries.term u z m) =
        fun z => (-1 : ℂ)^n * LSeries.term (LSeries.logMul^[n] u) z m := funext (ih u)
    rw [he, deriv_const_mul_field, (LSeries.hasDerivAt_term _ _ _).deriv]
    simp only [Function.iterate_succ_apply', pow_succ]
    ring

lemma term_analytic (u : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z => LSeries.term u z m) s := by
  exact (show Differentiable ℂ (fun z => LSeries.term u z m) from
    fun z => (LSeries.hasDerivAt_term u m z).differentiableAt).analyticAt s

lemma half_summable (u : ℕ → ℂ)
    (hu : Summable (fun m : ℕ => ‖u m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    LSeriesSummable u (1 / 2 : ℂ) := by
  apply summable_norm_iff.mp
  apply hu.congr
  intro m
  rw [LSeries.norm_term_eq]
  by_cases hm : m = 0
  · subst m
    norm_num
  · simp [hm, Real.rpow_neg (Nat.cast_nonneg m), div_eq_mul_inv]

lemma deriv_hasSum (u : ℕ → ℂ) (h : LSeries.abscissaOfAbsConv u < (1 : ℂ).re) (n : ℕ) :
    HasSum (fun m => iteratedDeriv n (fun z => LSeries.term u z m) (1 : ℂ))
      (iteratedDeriv n (LSeries u) (1 : ℂ)) := by
  rw [LSeries_iteratedDeriv n h]
  simp_rw [term_deriv]
  have hs : LSeriesSummable (LSeries.logMul^[n] u) (1 : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h)
  exact hs.hasSum.mul_left _

lemma product_hasSum (k n : ℕ) (u : ℕ → ℂ)
    (h : LSeries.abscissaOfAbsConv u < (1 : ℂ).re) :
    HasSum (fun m => iteratedDeriv n
      (fun s : ℂ => (zeta1 s ^ k / s) * LSeries.term u s m) 1)
      (iteratedDeriv n (fun s : ℂ => (zeta1 s ^ k / s) * LSeries u s) 1) := by
  have hg : AnalyticAt ℂ (fun s : ℂ => zeta1 s ^ k / s) 1 :=
    ((OwnerTitch.zeta1_analytic 1).pow k).div analyticAt_id one_ne_zero
  have hl : AnalyticAt ℂ (LSeries u) 1 := LSeries_analyticOnNhd u 1 h
  have he (m : ℕ) := iteratedDeriv_fun_mul (n := n) hg.contDiffAt (term_analytic u m 1).contDiffAt
  simp_rw [he]
  rw [iteratedDeriv_fun_mul hg.contDiffAt hl.contDiffAt]
  exact hasSum_sum (fun i (_ : i ∈ range (n+1)) => (deriv_hasSum u h (n-i)).mul_left
    ((n.choose i : ℂ) * iteratedDeriv i (fun s : ℂ => zeta1 s ^ k / s) 1))

lemma coeff_hasSum (k n : ℕ) (u : ℕ → ℂ)
    (h : LSeries.abscissaOfAbsConv u < (1 : ℂ).re) :
    HasSum (fun m => u m * resCoeff k (fun s => (m : ℂ) ^ (-s)) n)
      (resCoeff k (LSeries u) n) := by
  have he (m : ℕ) : (fun s : ℂ => (zeta1 s ^ k / s) * LSeries.term u s m) =
      fun s => u m * (zeta1 s ^ k * (m : ℂ) ^ (-s) / s) := by
    funext s
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [LSeries.term_zero, mul_zero, Nat.cast_zero]
      by_cases hs : s = 0
      · simp [hs]
      · rw [Complex.zero_cpow (neg_ne_zero.mpr hs)]
        simp
    · rw [LSeries.term_of_ne_zero hm, Complex.cpow_neg]
      ring
  have hmain : (fun s : ℂ => (zeta1 s ^ k / s) * LSeries u s) =
      fun s => zeta1 s ^ k * LSeries u s / s := by funext s; ring
  have H := (product_hasSum k n u h).div_const (n.factorial : ℂ)
  simp_rw [he, iteratedDeriv_const_mul_field, hmain] at H
  simpa only [resCoeff, mul_div_assoc] using H

theorem twistSum : TitchPlan.TwistSum := by
  intro k u T hu
  have hh := (half_summable u hu).abscissaOfAbsConv_le
  have h : LSeries.abscissaOfAbsConv u < (1 : ℂ).re :=
    lt_of_le_of_lt hh (by
      norm_num
      exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num))
  have H := hasSum_sum (fun j (_ : j ∈ range k) =>
    (coeff_hasSum k (k-1-j) u h).mul_left ((T : ℂ)^j / (j.factorial : ℂ)))
  have H' : HasSum (fun m => u m * ResPoly k (fun s => (m : ℂ) ^ (-s)) T)
      (ResPoly k (LSeries u) T) := by
    convert H using 1
    · funext m
      simp only [ResPoly, mul_sum]
      apply sum_congr rfl
      intros
      ring
    · rfl
  exact ⟨H'.summable, H'.tsum_eq.symm⟩

end TitchTwistSum1325
