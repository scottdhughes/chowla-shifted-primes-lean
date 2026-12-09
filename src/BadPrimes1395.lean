import SqTwistPlan
namespace T3Bad1395
open Finset ArithmeticFunction

lemma sum_bad_le (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    ∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n ≤
      (q : ℝ) * Real.log N := by
  classical
  let P := (Icc 1 q).filter Nat.Prime
  let U := P.biUnion (fun p => (Icc 1 (Nat.log p N)).image (fun k => p ^ k))
  have hsub : ((Icc 1 N).filter (fun n => ¬ Nat.Coprime n q ∧ IsPrimePow n)) ⊆ U := by
    intro n hn
    obtain ⟨hnI, hnc, hpp⟩ := mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hpd : p ∣ q := by
      by_contra h
      exact hnc ((hp.coprime_iff_not_dvd.mpr h).pow_left k)
    have hpq : p ≤ q := Nat.le_of_dvd (by omega) hpd
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hpq⟩, hp⟩,
      mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt (mem_Icc.mp hnI).2⟩, rfl⟩⟩
  calc
    _ = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ Nat.Coprime n q ∧ IsPrimePow n), vonMangoldt n := by
      simp only [← filter_filter]
      symm
      apply sum_filter_of_ne
      intro n hn hnz
      exact vonMangoldt_ne_zero_iff.mp hnz
    _ ≤ ∑ n ∈ U, vonMangoldt n := sum_le_sum_of_subset_of_nonneg hsub (by intros; exact vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ P, ∑ n ∈ (Icc 1 (Nat.log p N)).image (fun k => p ^ k), vonMangoldt n := by
      apply le_of_eq
      dsimp [U]
      rw [sum_biUnion <| by rw [pairwiseDisjoint_iff]; grind [Nat.Prime.pow_inj']]
    _ = ∑ p ∈ P, (Nat.log p N : ℝ) * Real.log p := by
      apply sum_congr rfl
      intro p hpP
      have hp := (mem_filter.mp hpP).2
      rw [sum_image (fun a _ b _ hab => Nat.pow_right_injective hp.two_le hab)]
      have he : ∀ k ∈ Icc 1 (Nat.log p N), vonMangoldt (p ^ k) = Real.log p := by
        intro k hk
        rw [vonMangoldt_apply_pow (by have := (mem_Icc.mp hk).1; omega), vonMangoldt_apply_prime hp]
      simp_rw [sum_congr rfl he]
      simp
    _ ≤ ∑ p ∈ P, Real.log N := by
      apply sum_le_sum
      intro p hpP
      have hp := (mem_filter.mp hpP).2
      have he := Nat.pow_log_le_self p (by omega : N ≠ 0)
      have hh := Real.log_le_log (by exact pow_pos (by exact_mod_cast hp.pos) _ : (0 : ℝ) < (p : ℝ) ^ Nat.log p N)
        (show (p : ℝ) ^ Nat.log p N ≤ N by exact_mod_cast he)
      simpa only [Real.log_pow] using hh
    _ ≤ (q : ℝ) * Real.log N := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg N)
      exact_mod_cast (calc P.card ≤ (Icc 1 q).card := card_filter_le _ _
                          _ = q := by simp)

lemma primitive_error (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q)
    (x : ℝ) (hx : 2 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (vonMangoldt n : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊, χ.primitiveCharacter n * (vonMangoldt n : ℂ))‖ ≤
      (q : ℝ) * Real.log x := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by norm_num; linarith)
  have hterm : ∀ n ∈ Icc 1 ⌊x⌋₊,
      ‖χ n * (vonMangoldt n : ℂ) - χ.primitiveCharacter n * (vonMangoldt n : ℂ)‖ ≤
      if ¬ Nat.Coprime n q then vonMangoldt n else 0 := by
    intro n hn
    by_cases hc : Nat.Coprime n q
    · have he := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hc)
      simp only [Int.cast_natCast] at he
      rw [he, sub_self, norm_zero, if_neg (not_not.mpr hc)]
    · have hz : χ n = 0 := MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
      rw [hz, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, if_pos hc]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)
  calc
    _ = ‖∑ n ∈ Icc 1 ⌊x⌋₊, (χ n * (vonMangoldt n : ℂ) -
        χ.primitiveCharacter n * (vonMangoldt n : ℂ))‖ := by rw [sum_sub_distrib]
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖χ n * (vonMangoldt n : ℂ) -
        χ.primitiveCharacter n * (vonMangoldt n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n := by
      rw [sum_filter]
      exact sum_le_sum hterm
    _ ≤ (q : ℝ) * Real.log ⌊x⌋₊ := sum_bad_le q ⌊x⌋₊ hq hN
    _ ≤ (q : ℝ) * Real.log x := by
      gcongr
      exact Nat.floor_le (by linarith)
end T3Bad1395
