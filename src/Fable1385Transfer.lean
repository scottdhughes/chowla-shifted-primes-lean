import SqTwistPlan

/-!
# Proof of `SqTwistPlan.Transfer` (node n37 of SqTwist)

Partial summation from a log-weighted prime sum to a band sum, with any weight `a` on the
primes and any density `κ`. Written afresh in this namespace after the pattern of the pack
mertens' `N20Abel` and `N20Bound` (which treat `a = 1`, `κ = 1` and a band sum over
`Finset.range`); here the sums are over `Icc 1 ⌊·⌋₊`, as in `Sq.bBand` and in `Transfer`.

With `A = exp w`, `B = exp (c w)` and `S(t) = ∑_{p ≤ t} a(p) log p / p`, Abel summation with
`f = (log t)⁻¹` gives `∑_{A < p ≤ B} a(p)/p = S(B)/(c w) − S(A)/w + ∫_{(A,B]} S(t) / (t log² t) dt`.
Writing `S(t) = κ log t + E(t)` with `|E| ≤ C0` on `[2, ∞)` (and `A ≥ 2`), the main terms give
`κ log c`, and the error is at most `C0/(c w) + C0/w + C0 (1/w − 1/(c w)) = 2 C0 / w`.
No sign condition on `a`, `κ` or `C0` is used.
-/

open Real MeasureTheory Finset

namespace Fable1385Transfer

/-- Coefficients: `a k * log k / k` on primes, `0` elsewhere. -/
noncomputable def wCoef (a : ℕ → ℝ) (k : ℕ) : ℝ := if k.Prime then a k * Real.log k / k else 0

/-- The weighted prime sum of the hypothesis of `SqTwistPlan.Transfer`. -/
noncomputable def wSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, a p * Real.log p / (p : ℝ)

theorem wSum_eq_sum_Icc_zero (a : ℕ → ℝ) (x : ℝ) :
    wSum a x = ∑ k ∈ Icc 0 ⌊x⌋₊, wCoef a k := by
  have hset : (Icc 1 ⌊x⌋₊).filter Nat.Prime = (Icc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩
      exact ⟨⟨Nat.zero_le _, h2⟩, hp⟩
    · rintro ⟨⟨_, h2⟩, hp⟩
      exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
  unfold wSum wCoef
  rw [hset, Finset.sum_filter]

/-- The band sum, in the form of the left side of Abel's identity. -/
theorem wBand_eq_ioc (a : ℕ → ℝ) (c w : ℝ) :
    ∑ p ∈ (Icc 1 ⌊Real.exp (c * w)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)),
        a p / (p : ℝ) =
      ∑ k ∈ Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊, (Real.log k)⁻¹ * wCoef a k := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hset : (Icc 1 ⌊Real.exp (c * w)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))
      = (Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
    ext k
    simp only [mem_filter, mem_Icc, mem_Ioc, Nat.floor_lt ha]
    constructor
    · rintro ⟨⟨_, h2⟩, hp, hw⟩
      exact ⟨⟨hw, h2⟩, hp⟩
    · rintro ⟨⟨hw, h2⟩, hp⟩
      exact ⟨⟨hp.one_lt.le, h2⟩, hp, hw⟩
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold wCoef
  split_ifs with hp
  · have hk : (1 : ℝ) < k := by exact_mod_cast hp.one_lt
    have hl : Real.log k ≠ 0 := (Real.log_pos hk).ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

/-- Abel's identity for the weighted band sum, with the derivative of `(log t)⁻¹` written out. -/
theorem weighted_abel (a : ℕ → ℝ) (c w : ℝ) (hc : 1 ≤ c) (hw : 0 < w) :
    ∑ p ∈ (Icc 1 ⌊Real.exp (c * w)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)),
        a p / (p : ℝ) =
      (c * w)⁻¹ * wSum a (Real.exp (c * w)) - w⁻¹ * wSum a (Real.exp w)
        + ∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)), t⁻¹ / Real.log t ^ 2 * wSum a t := by
  have ha : (0 : ℝ) ≤ Real.exp w := (Real.exp_pos w).le
  have hab : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : (1 : ℝ) < Real.exp w := Real.one_lt_exp_iff.mpr hw
  have hdiff : ∀ t ∈ Set.Icc (Real.exp w) (Real.exp (c * w)),
      DifferentiableAt ℝ (fun x => (Real.log x)⁻¹) t := by
    intro t ht
    have := ht.1
    exact Real.differentiableAt_inv_log (by linarith) (by linarith) (by linarith)
  have hint : IntegrableOn (deriv (fun x => (Real.log x)⁻¹))
      (Set.Icc (Real.exp w) (Real.exp (c * w))) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have key := sum_mul_eq_sub_sub_integral_mul (wCoef a) (f := fun x => (Real.log x)⁻¹)
    ha hab hdiff hint
  simp only [Real.deriv_inv_log, Real.log_exp] at key
  rw [wBand_eq_ioc, key, wSum_eq_sum_Icc_zero, wSum_eq_sum_Icc_zero]
  have hneg : (∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        -t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, wCoef a k)
      = -∫ t in Set.Ioc (Real.exp w) (Real.exp (c * w)),
        t⁻¹ / Real.log t ^ 2 * ∑ k ∈ Icc 0 ⌊t⌋₊, wCoef a k := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext t
    ring
  simp only [wSum_eq_sum_Icc_zero]
  rw [hneg]
  ring

/-- The estimate of the right side of Abel's identity, for endpoints `2 ≤ A ≤ B` with
`log A = w`, `log B = c w`. -/
theorem weighted_bound (a : ℕ → ℝ) (κ C0 : ℝ)
    (hF : ∀ x : ℝ, 2 ≤ x → |wSum a x - κ * Real.log x| ≤ C0)
    (A B c w : ℝ) (hA2 : 2 ≤ A) (hAB : A ≤ B) (hc : 1 ≤ c) (hw0 : 0 < w)
    (hlogA : Real.log A = w) (hlogB : Real.log B = c * w) :
    |(c * w)⁻¹ * wSum a B - w⁻¹ * wSum a A
        + (∫ t in Set.Ioc A B, t⁻¹ / Real.log t ^ 2 * wSum a t)
        - κ * Real.log c| ≤ 2 * C0 / w := by
  have hA1 : 1 < A := by linarith
  have hB1 : 1 < B := by linarith
  have hc0 : 0 < c := by linarith
  have hcw0 : 0 < c * w := mul_pos hc0 hw0
  -- continuity and integrability on `[A, B]`
  have hg_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Icc A B) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
    fun_prop
  have hh_cont : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc A B) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have := ht.1
    have : t ≠ 0 := by linarith
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop
  have hg_int : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t ^ 2) (Set.Ioc A B) :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh_int : IntegrableOn (fun t : ℝ => κ * (t⁻¹ / Real.log t)) (Set.Ioc A B) :=
    (hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul κ
  have hgS_int : IntegrableOn
      (fun t : ℝ => t⁻¹ / Real.log t ^ 2 * wSum a t) (Set.Ioc A B) := by
    have := integrableOn_mul_sum_Icc (wCoef a) (m := 0) (by linarith) hg_cont.integrableOn_Icc
    simp only [← wSum_eq_sum_Icc_zero] at this
    exact this.mono_set Set.Ioc_subset_Icc_self
  -- the two evaluations
  have hE1 : ∫ t in Set.Ioc A B, κ * (t⁻¹ / Real.log t) = κ * Real.log c := by
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hAB,
      integral_inv_div_log hA1 hB1, hlogA, hlogB, Real.log_mul hc0.ne' hw0.ne']
    ring
  have hE2 : ∫ t in Set.Ioc A B, t⁻¹ / Real.log t ^ 2 = w⁻¹ - (c * w)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hAB, integral_inv_div_log_sq hA1 hB1, hlogA, hlogB]
  -- the integral error
  have hI : |(∫ t in Set.Ioc A B, t⁻¹ / Real.log t ^ 2 * wSum a t)
      - κ * Real.log c| ≤ C0 * (w⁻¹ - (c * w)⁻¹) := by
    rw [← hE1, ← MeasureTheory.integral_sub hgS_int hh_int, ← hE2,
      ← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
    apply MeasureTheory.norm_integral_le_of_norm_le (MeasureTheory.Integrable.const_mul hg_int C0)
    apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    have heq : t⁻¹ / Real.log t ^ 2 * wSum a t - κ * (t⁻¹ / Real.log t)
        = t⁻¹ / Real.log t ^ 2 * (wSum a t - κ * Real.log t) := by
      field_simp
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm C0]
    exact mul_le_mul_of_nonneg_left (hF t ht2) (by positivity)
  -- the two boundary terms
  have hX : |(c * w)⁻¹ * (wSum a B - κ * (c * w))| ≤ (c * w)⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcw0)]
    have := hF B (by linarith)
    rw [hlogB] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hcw0).le
  have hY : |w⁻¹ * (wSum a A - κ * w)| ≤ w⁻¹ * C0 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hw0)]
    have := hF A hA2
    rw [hlogA] at this
    exact mul_le_mul_of_nonneg_left this (inv_pos.mpr hw0).le
  -- assemble
  have hcancB : (c * w)⁻¹ * (κ * (c * w)) = κ := by
    field_simp
  have hcancA : w⁻¹ * (κ * w) = κ := by
    field_simp
  have hdecomp : (c * w)⁻¹ * wSum a B - w⁻¹ * wSum a A
        + (∫ t in Set.Ioc A B, t⁻¹ / Real.log t ^ 2 * wSum a t) - κ * Real.log c
      = (c * w)⁻¹ * (wSum a B - κ * (c * w)) - w⁻¹ * (wSum a A - κ * w)
        + ((∫ t in Set.Ioc A B, t⁻¹ / Real.log t ^ 2 * wSum a t) - κ * Real.log c) := by
    linear_combination hcancB - hcancA
  have htot : 2 * C0 / w = (c * w)⁻¹ * C0 + w⁻¹ * C0 + C0 * (w⁻¹ - (c * w)⁻¹) := by
    ring
  rw [hdecomp, htot]
  have hX' := abs_le.mp hX
  have hY' := abs_le.mp hY
  have hI' := abs_le.mp hI
  exact abs_le.mpr ⟨by linarith [hX'.1, hY'.2, hI'.1], by linarith [hX'.2, hY'.1, hI'.2]⟩

/-- `SqTwistPlan.Transfer` (node n37). -/
theorem transfer : SqTwistPlan.Transfer := by
  intro a κ C0 hF c w hc hw
  have hF' : ∀ x : ℝ, 2 ≤ x → |wSum a x - κ * Real.log x| ≤ C0 := hF
  have hw0 : 0 < w := lt_of_lt_of_le (Real.log_pos one_lt_two) hw
  have hA2 : (2 : ℝ) ≤ Real.exp w := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp w := Real.exp_le_exp.mpr hw
  have hAB : Real.exp w ≤ Real.exp (c * w) := Real.exp_le_exp.mpr (by nlinarith)
  rw [weighted_abel a c w hc hw0]
  exact weighted_bound a κ C0 hF' (Real.exp w) (Real.exp (c * w)) c w hA2 hAB hc hw0
    (Real.log_exp w) (Real.log_exp (c * w))

end Fable1385Transfer
