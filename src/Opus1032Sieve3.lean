import MobPlan

namespace Opus1032

open Finset

lemma s3_finite_union_count {ι τ : Type*} [DecidableEq ι] [DecidableEq τ]
    (I : Finset ι) (J : Finset τ) (P : ι → Prop) [DecidablePred P]
    (Q : τ → ι → Prop) [∀ j, DecidablePred (Q j)]
    (hcover : ∀ n ∈ I, P n → ∃ j ∈ J, Q j n) :
    ((I.filter P).card : ℝ) ≤ ∑ j ∈ J, ((I.filter (Q j)).card : ℝ) := by
  have hsub : I.filter P ⊆ J.biUnion (fun j => I.filter (Q j)) := by
    intro n hn
    obtain ⟨j, hj, hq⟩ := hcover n (mem_filter.mp hn).1 (mem_filter.mp hn).2
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨(mem_filter.mp hn).1, hq⟩⟩
  exact_mod_cast (card_le_card hsub).trans (card_biUnion_le)

lemma s3_integer_divisibility_of_toNat (p : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    (p : ℤ) ∣ z ↔ p ∣ z.toNat := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz]

lemma s3_bandPrimes_mono (x κ θ c : ℝ)
    (W V : Finset (Fin (MobPlan.Nstar x κ θ c))) (h : W ⊆ V) :
    MobPlan.bandPrimes x κ θ c W ⊆ MobPlan.bandPrimes x κ θ c V := by
  intro p hp
  obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨i, h hi, hp⟩

lemma s3_norm_le_card (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (t : ℕ → ℂ)
    (ht : ∀ n, ‖t n‖ ≤ 1) :
    ‖∑ n ∈ I, if P n then t n else 0‖ ≤ ((I.filter P).card : ℝ) := by
  rw [← Finset.sum_filter]
  calc ‖∑ n ∈ I.filter P, t n‖ ≤ ∑ n ∈ I.filter P, ‖t n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ I.filter P, (1 : ℝ) := Finset.sum_le_sum (fun n _ => ht n)
    _ = ((I.filter P).card : ℝ) := by simp

lemma s3_term_nonneg (p : ℕ) : 0 ≤ Real.log p / p := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (Nat.cast_nonneg p)

/-- The S3 count from MarkedSplit (b), (c) and SieveTwo (fixed statement; proof to be supplied). -/
theorem s3_bound (hAmp : MobPlan.AmpBridge) (hSplit : MobPlan.MarkedSplit) (hSieve : MobPlan.SieveTwo)
    (x κ θ c : ℝ) (hx : 1 < x) (hκ : 0 < κ) (hc : 1 ≤ c) (K1 K2 : ℕ)
    (a1 a2 : ℕ) (b1 b2 : ℤ) (Y1 Y2 : ℕ) (D P : ℝ) (hD : 1 ≤ D) (hP0 : 0 ≤ P)
    (hlevel : 8 * ∑ p ∈ MobPlan.bandPrimes x κ θ c univ, Real.log p / p ≤ Real.log D)
    (hprime : ∀ p ∈ MobPlan.bandPrimes x κ θ c univ,
      2 < p ∧ ¬ (p : ℤ) ∣ (a1 : ℤ) * (a2 : ℤ) * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1))
    (hpos : ∀ n ∈ Ioc Y1 Y2, 0 < (a1 : ℤ) * (n : ℤ) + b1 ∧ 0 < (a2 : ℤ) * (n : ℤ) + b2)
    (hP : ∀ T' : Finset (Fin (MobPlan.Nstar x κ θ c)), T'.card ≤ K1 + K2 →
      ∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'), (1 - 2 / (p : ℝ)) ≤ P)
    (t : ℕ → ℂ) (ht : ∀ n, ‖t n‖ ≤ 1) :
    ‖∑ n ∈ Ioc Y1 Y2,
        if ¬ K1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat) ∧
          ¬ K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a1 : ℤ) * (n : ℤ) + b1).toNat) then t n else 0‖ ≤
      ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K1 * ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K2 *
        (2 * ((Y2 - Y1 : ℕ) : ℝ) * P + D * (1 + Real.log D) ^ 6) := by
  have hB0 : 0 ≤ 2 * ((Y2 - Y1 : ℕ) : ℝ) * P + D * (1 + Real.log D) ^ 6 := by
    have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
    have h1 : 0 ≤ 2 * ((Y2 - Y1 : ℕ) : ℝ) * P := mul_nonneg (by positivity) hP0
    have h2 : 0 ≤ D * (1 + Real.log D) ^ 6 := mul_nonneg (by linarith) (pow_nonneg (by linarith) 6)
    linarith
  refine (s3_norm_le_card _ _ t ht).trans ?_
  obtain ⟨L1, hL1⟩ : ∃ L : Finset (Finset (Fin (MobPlan.Nstar x κ θ c))),
      L = (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K1) :=
    ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L : Finset (Finset (Fin (MobPlan.Nstar x κ θ c))),
      L = (univ : Finset (Fin (MobPlan.Nstar x κ θ c))).powerset.filter (fun T' => T'.card < K2) :=
    ⟨_, rfl⟩
  have hcover : ∀ n ∈ Ioc Y1 Y2,
      (¬ K1 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a2 : ℤ) * (n : ℤ) + b2).toNat) ∧
        ¬ K2 ≤ Amp.varpi (MobPlan.bands x κ θ c) (((a1 : ℤ) * (n : ℤ) + b1).toNat)) →
      ∃ j ∈ L1 ×ˢ L2, ∀ p ∈ MobPlan.bandPrimes x κ θ c (univ \ (j.1 ∪ j.2)),
        ¬ (p : ℤ) ∣ (a1 : ℤ) * (n : ℤ) + b1 ∧ ¬ (p : ℤ) ∣ (a2 : ℤ) * (n : ℤ) + b2 := by
    intro n hn hPn
    obtain ⟨T', hT'c, hT'⟩ := hSplit.2.1 x κ θ c K1 _ (not_le.mp hPn.1)
    obtain ⟨T'', hT''c, hT''⟩ := hSplit.2.1 x κ θ c K2 _ (not_le.mp hPn.2)
    refine ⟨(T', T''), ?_, ?_⟩
    · rw [hL1, hL2, mem_product, mem_filter, mem_filter, mem_powerset, mem_powerset]
      exact ⟨⟨subset_univ _, hT'c⟩, ⟨subset_univ _, hT''c⟩⟩
    · intro p hp
      have hp1 : p ∈ MobPlan.bandPrimes x κ θ c (univ \ T'') :=
        s3_bandPrimes_mono x κ θ c _ _ (fun i hi => by
          simp only [mem_sdiff, mem_union, mem_univ, true_and] at hi ⊢; tauto) hp
      have hp2 : p ∈ MobPlan.bandPrimes x κ θ c (univ \ T') :=
        s3_bandPrimes_mono x κ θ c _ _ (fun i hi => by
          simp only [mem_sdiff, mem_union, mem_univ, true_and] at hi ⊢; tauto) hp
      have hpos' := hpos n hn
      constructor
      · rw [s3_integer_divisibility_of_toNat p _ hpos'.1.le]
        exact hT'' p hp1
      · rw [s3_integer_divisibility_of_toNat p _ hpos'.2.le]
        exact hT' p hp2
  refine (s3_finite_union_count _ _ _ _ hcover).trans ?_
  have hj : ∀ j ∈ L1 ×ˢ L2, (((Ioc Y1 Y2).filter (fun n : ℕ =>
        ∀ p ∈ MobPlan.bandPrimes x κ θ c (univ \ (j.1 ∪ j.2)),
        ¬ (p : ℤ) ∣ (a1 : ℤ) * (n : ℤ) + b1 ∧ ¬ (p : ℤ) ∣ (a2 : ℤ) * (n : ℤ) + b2)).card : ℝ) ≤
      2 * ((Y2 - Y1 : ℕ) : ℝ) * P + D * (1 + Real.log D) ^ 6 := by
    intro j hjm
    rw [hL1, hL2, mem_product, mem_filter, mem_filter] at hjm
    obtain ⟨⟨_, hj1⟩, ⟨_, hj2⟩⟩ := hjm
    have hsub : MobPlan.bandPrimes x κ θ c (univ \ (j.1 ∪ j.2)) ⊆
        MobPlan.bandPrimes x κ θ c univ :=
      s3_bandPrimes_mono x κ θ c _ _ (subset_univ _)
    have hS : ∀ p ∈ MobPlan.bandPrimes x κ θ c (univ \ (j.1 ∪ j.2)), p.Prime ∧ 2 < p ∧
        ¬ (p : ℤ) ∣ (a1 : ℤ) * (a2 : ℤ) * ((a1 : ℤ) * b2 - (a2 : ℤ) * b1) := by
      intro p hp
      exact ⟨((hAmp.2.2.2.2 x κ θ c hx hκ hc).1 _ p hp).1, (hprime p (hsub hp)).1,
        (hprime p (hsub hp)).2⟩
    have hlev : 8 * ∑ p ∈ MobPlan.bandPrimes x κ θ c (univ \ (j.1 ∪ j.2)), Real.log p / p ≤
        Real.log D := by
      refine le_trans ?_ hlevel
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => Real.log p / p)
        (fun p _ _ => s3_term_nonneg p)
      linarith
    have hsv := hSieve _ a1 a2 b1 b2 Y1 Y2 D hS hD hlev
    have hprod := hP (j.1 ∪ j.2) (by
      have := card_union_le j.1 j.2
      omega)
    have h2 : 2 * ((Y2 - Y1 : ℕ) : ℝ) *
          ∏ p ∈ MobPlan.bandPrimes x κ θ c (univ \ (j.1 ∪ j.2)), (1 - 2 / (p : ℝ)) ≤
        2 * ((Y2 - Y1 : ℕ) : ℝ) * P := mul_le_mul_of_nonneg_left hprod (by positivity)
    linarith
  refine (Finset.sum_le_sum hj).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
  have hc1 : ((L1.card : ℕ) : ℝ) ≤ ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K1 := by
    rw [hL1]; exact_mod_cast (hSplit.2.2.1 x κ θ c K1).1
  have hc2 : ((L2.card : ℕ) : ℝ) ≤ ((MobPlan.Nstar x κ θ c : ℝ) + 1) ^ K2 := by
    rw [hL2]; exact_mod_cast (hSplit.2.2.1 x κ θ c K2).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)) hB0

end Opus1032
