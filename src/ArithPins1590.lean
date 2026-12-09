import ArithCore1590

namespace OmegaSD1590
open Finset OmegaSD OmegaSDPlan

theorem bwz_zero_delta (w : ℝ) : ∀ n : ℕ, bwz w 0 n = if n = 1 then 1 else 0 := by
  have ha : aAF w 0 = 1 := by
    ext n
    by_cases hn1 : n = 1
    · subst n; simp [hw]
    by_cases hn0 : n = 0
    · subst n; simp
    have hc : ArithmeticFunction.cardFactors n ≠ 0 := by
      rw [ne_eq, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]
      exact not_or.mpr ⟨hn0, hn1⟩
    simp [aAF_apply, zero_pow hc, ArithmeticFunction.one_apply, hn1]
  have hd : dzAF 0 = 1 := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (dzAF_multiplicative _) _ ArithmeticFunction.isMultiplicative_one).mpr
    intro p j hp
    rw [dzAF_apply, dz_prime_pow _ hp, dzPP, ascPochhammer_eval_zero,
      ArithmeticFunction.one_apply]
    cases j with
    | zero => simp
    | succ j => simp [hp.ne_one]
  intro n
  rw [bwz_eq_bAF]
  simp only [bAF, neg_zero, ha, hd, mul_one, ArithmeticFunction.one_apply]

theorem planPin (hLocal : BwzLocal) : PlanPin := by
  have hw9 : aw 5 9 = 2 := by
    norm_num [aw, hw, Nat.primeFactors, Finset.filter_singleton]
  have hw8 : aw 5 8 = 0 := by norm_num [aw]
  refine ⟨hw9, hw8, hLocal.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w z
    have h := hLocal.2.2.1 w z 1
    simpa [dzPP] using h
  · intro z
    have h := hLocal.2.2.2 3 z 3 1 (by norm_num) (by norm_num)
    norm_num [sum_range_succ, dzPP] at h
    linear_combination h
  · intro z
    have h := hLocal.2.2.2 5 z 5 1 (by norm_num) (by norm_num)
    norm_num [sum_range_succ, dzPP] at h
    linear_combination h
  · intro z
    have h := hLocal.2.2.2 4 z 5 1 (by norm_num) (by norm_num)
    norm_num [sum_range_succ, dzPP] at h
    linear_combination h
  · intro w z
    have h := hLocal.2.2.1 w z 2
    norm_num [dzPP, ascPochhammer_succ_right] at h
    linear_combination h
  · intro w
    simp only [Gfun, F1, bwz_zero_delta, add_zero, Complex.Gamma_one, inv_one, mul_one]
    rw [tsum_eq_single 1]
    · norm_num
    · intro n hn
      simp [hn]

end OmegaSD1590
