import TailSum1329

open Finset Titch Filter Topology
namespace DiscTail1329

noncomputable def g (k : ℕ) (n : ℕ) : ℝ :=
  2 ^ (k + 2) * ((n : ℝ) ^ (-(1/2 : ℝ)) / n) + 4 * (1 / (n : ℝ) ^ 2)

noncomputable def b (k : ℕ) (h : ℤ) (q : Nat.Primes) : ℝ :=
  g k q + if ((q : ℕ) : ℤ) ∣ h then 2 ^ (k + 1) + 1 else 0

lemma b_nonneg (k : ℕ) (h : ℤ) (q : Nat.Primes) : 0 ≤ b k h q := by
  unfold b g
  split_ifs <;> positivity

lemma b_summable (k : ℕ) (h : ℤ) (hh : h ≠ 0) : Summable (b k h) := by
  classical
  let e : Nat.Primes → ℝ := fun q =>
    if ((q : ℕ) : ℤ) ∣ h then 2 ^ (k + 1) + 1 else 0
  have hfin : {q : Nat.Primes | ((q : ℕ) : ℤ) ∣ h}.Finite := by
    refine Set.Finite.subset ((Set.finite_Icc 0 h.natAbs).preimage
      Nat.Primes.coe_nat_injective.injOn) ?_
    intro q hd
    exact ⟨Nat.zero_le _, Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Int.natCast_dvd.mp hd)⟩
  have he : Summable e := by
    apply summable_of_ne_finset_zero (s := hfin.toFinset)
    intro q hq
    have hn : ¬ ((q : ℕ) : ℤ) ∣ h := by simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hq
    simp [e, hn]
  have hg : Summable (fun q : Nat.Primes => g k q) :=
    (OwnerTitch.summable_majorant k (1/2) (by norm_num)).comp_injective
      Nat.Primes.coe_nat_injective
  exact hg.add he

lemma divisor_deviation (k : ℕ) (h : ℤ) (q : ℕ) (hq : q.Prime) (hd : (q : ℤ) ∣ h)
    (s : ℂ) (hs : 0 ≤ s.re) :
    ‖locFactor k h q s - 1‖ ≤ 2 ^ (k + 1) + 1 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq0 : (0 : ℝ) < q := by linarith
  have hz : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hq.pos]
    simp only [Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hden : ‖(q : ℂ) - 1‖ = (q : ℝ) - 1 := by
    have he : (q : ℂ) - 1 = (((q : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hdiv : ‖(q : ℂ) / ((q : ℂ) - 1)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_natCast, hden, div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)]
    linarith
  have hsub : ‖1 - (q : ℂ) ^ (-s)‖ ≤ 2 := by
    have ht := norm_sub_le (1 : ℂ) ((q : ℂ) ^ (-s))
    simp only [norm_one] at ht
    linarith
  have hf : ‖locFactor k h q s‖ ≤ 2 ^ (k + 1) := by
    rw [locFactor, if_pos hd, norm_mul, norm_pow]
    calc _ ≤ 2 * 2 ^ k := mul_le_mul hdiv (pow_le_pow_left₀ (norm_nonneg _) hsub k) (by positivity) (by norm_num)
      _ = _ := by ring
  have ht := norm_sub_le (locFactor k h q s) 1
  simp only [norm_one] at ht
  linarith

lemma deviation_le_b (k : ℕ) (h : ℤ) (q : Nat.Primes) (s : ℂ) (hs : 1/2 ≤ s.re) :
    ‖locFactor k h q s - 1‖ ≤ b k h q := by
  classical
  by_cases hd : ((q : ℕ) : ℤ) ∣ h
  · have ht := divisor_deviation k h q q.prop hd s (by linarith)
    have hg : 0 ≤ g k q := by unfold g; positivity
    simp only [b, if_pos hd]
    linarith
  · have ht := OwnerTitch.factor_bound k h s (by linarith) q q.prop hd
    have hq1 : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.prop.one_le
    have hp : ((q : ℕ) : ℝ) ^ (-s.re) ≤ ((q : ℕ) : ℝ) ^ (-(1/2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    simp only [b, if_neg hd, add_zero, g]
    exact ht.trans (by gcongr)

lemma norm_prod_uniform (k : ℕ) (h : ℤ) (hh : h ≠ 0) (t : Finset Nat.Primes)
    (s : ℂ) (hs : 1/2 ≤ s.re) :
    ‖∏ q ∈ t, locFactor k h q s‖ ≤ Real.exp (∑' q, b k h q) := by
  have hsum : ∑ q ∈ t, b k h q ≤ ∑' q, b k h q :=
    (b_summable k h hh).sum_le_tsum t (fun q _ => b_nonneg k h q)
  calc
    _ ≤ ∏ q ∈ t, ‖locFactor k h q s‖ := norm_prod_le _ _
    _ ≤ ∏ q ∈ t, Real.exp (b k h q) := by
      apply Finset.prod_le_prod₀ (fun q _ => norm_nonneg _)
      intro q _
      have hnorm : ‖locFactor k h q s‖ ≤ b k h q + 1 := by
        have ht := norm_le_norm_sub_add (locFactor k h q s) 1
        simp only [norm_one] at ht
        linarith [deviation_le_b k h q s hs]
      exact hnorm.trans (Real.add_one_le_exp _)
    _ = Real.exp (∑ q ∈ t, b k h q) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hsum

noncomputable def smallPrimes (w : ℝ) : Finset Nat.Primes :=
  (Icc 1 ⌊w⌋₊).subtype Nat.Prime

lemma Aw_eq_prod (k : ℕ) (h : ℤ) (w : ℝ) (s : ℂ) :
    Aw k h w s = ∏ q ∈ smallPrimes w, locFactor k h q s := by
  unfold Aw smallPrimes
  exact (Finset.prod_subtype_eq_prod_filter (s := Icc 1 ⌊w⌋₊) (fun q : ℕ => locFactor k h q s)).symm

lemma mem_smallPrimes (w : ℝ) (hw : 0 ≤ w) (q : Nat.Primes) :
    q ∈ smallPrimes w ↔ ((q : ℕ) : ℝ) ≤ w := by
  rcases q with ⟨q, hq⟩
  change (⟨q, hq⟩ : Subtype Nat.Prime) ∈ (Icc 1 ⌊w⌋₊).subtype Nat.Prime ↔ (q : ℝ) ≤ w
  rw [Finset.mem_subtype, Finset.mem_Icc]
  exact ⟨fun hp => (Nat.le_floor_iff hw).mp hp.2,
    fun hp => ⟨hq.one_le, (Nat.le_floor_iff hw).mpr hp⟩⟩

end DiscTail1329
