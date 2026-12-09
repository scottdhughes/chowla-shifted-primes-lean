import FiniteGlue1029

open scoped BigOperators
open Finset
namespace MobRootLocal1029

/-- One-residue low-marked bound, with the sieve remainder left explicit. -/
theorem low_marked_bound
    (hSplit : MobPlan.MarkedSplit) (hSieve : MobPlan.SieveOne)
    (x κ θ c : ℝ) (a : ℕ) (b : ℤ) (Y1 Y2 K : ℕ)
    (hbase : 0 ≤ (a : ℤ) * (Y1 : ℤ) + b)
    (hprimes : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ, p.Prime ∧ ¬ p ∣ a)
    (D V R : ℝ) (hD : 1 ≤ D) (hV : 0 ≤ V)
    (hlevel : 4 * ∑ p ∈ MobPlan.bandPrimes x κ θ c univ, Real.log p / p ≤ Real.log D)
    (hprod : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card < K →
      ∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), (1 - 1 / (p : ℝ)) ≤ V)
    (hcount : ((((univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
      (fun T' => T'.card < K)).card) : ℝ) ≤ R)
    (t : ℕ → ℂ) (ht : ∀ n, ‖t n‖ ≤ 1) :
    ‖∑ n ∈ Ioc Y1 Y2,
      if Amp.varpi (MobPlan.bands x κ θ c) (((a : ℤ) * (n : ℤ) + b).toNat) < K
      then t n else 0‖ ≤
      R * (2 * ((Y2 - Y1 : ℕ) : ℝ) * V + D * (1 + Real.log D) ^ 3) := by
  classical
  let I := Ioc Y1 Y2
  let J := (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter
    (fun T' => T'.card < K)
  let P (n : ℕ) := Amp.varpi (MobPlan.bands x κ θ c) (((a : ℤ) * (n : ℤ) + b).toNat) < K
  let Q (T' : Finset (Fin (MobPlan.Nstar x κ θ c))) (n : ℕ) :=
    ∀ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), ¬ (p : ℤ) ∣ (a : ℤ) * (n : ℤ) + b
  have hz (n : ℕ) (hn : n ∈ I) : 0 ≤ (a : ℤ) * (n : ℤ) + b := by
    have hy : (Y1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (mem_Ioc.mp hn).1.le
    nlinarith
  have hcover : ∀ n ∈ I, P n → ∃ T' ∈ J, Q T' n := by
    intro n hn hp
    obtain ⟨T', hT', hno⟩ := hSplit.2.1 x κ θ c K _ hp
    refine ⟨T', mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hT'⟩, ?_⟩
    intro p hpm hdiv
    exact hno p hpm ((integer_divisibility_of_toNat p _ (hz n hn)).mp hdiv)
  have hsubset (T' : Finset (Fin (MobPlan.Nstar x κ θ c))) :
      MobPlan.bandPrimes x κ θ c (univ \ T') ⊆ MobPlan.bandPrimes x κ θ c univ :=
    bandPrimes_mono x κ θ c _ _ (subset_univ _)
  have hsum (T' : Finset (Fin (MobPlan.Nstar x κ θ c))) :
      ∑ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), Real.log p / p ≤
        ∑ p ∈ MobPlan.bandPrimes x κ θ c univ, Real.log p / p := by
    apply sum_le_sum_of_subset_of_nonneg (hsubset T')
    intro p hp hnp
    have hprime := (hprimes p hp).1
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (by positivity)
  have hsieve : ∀ T' ∈ J, ((I.filter (Q T')).card : ℝ) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) * V + D * (1 + Real.log D) ^ 3 := by
    intro T' hT'
    have hs := hSieve (MobPlan.bandPrimes x κ θ c (univ \ T')) a b Y1 Y2 D
      (fun p hp => hprimes p (hsubset T' hp)) hD
      ((mul_le_mul_of_nonneg_left (hsum T') (by norm_num)).trans hlevel)
    apply hs.trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hprod T' (mem_filter.mp hT').2)
        (show 0 ≤ 2 * ((Y2 - Y1 : ℕ) : ℝ) by positivity)) (le_refl _)
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  calc
    _ ≤ ∑ n ∈ I, ‖if P n then t n else 0‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ I, if P n then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hp : P n
      · simpa only [if_pos hp] using ht n
      · simp only [if_neg hp, norm_zero, le_refl]
    _ = ((I.filter P).card : ℝ) := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ T' ∈ J, ((I.filter (Q T')).card : ℝ) := finite_union_count I J P Q hcover
    _ ≤ ∑ _T' ∈ J, (2 * ((Y2 - Y1 : ℕ) : ℝ) * V + D * (1 + Real.log D) ^ 3) := sum_le_sum hsieve
    _ = (J.card : ℝ) * (2 * ((Y2 - Y1 : ℕ) : ℝ) * V + D * (1 + Real.log D) ^ 3) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

end MobRootLocal1029
