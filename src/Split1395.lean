import SqTwistPlan
namespace T3Split1395
open Finset ArithmeticFunction
noncomputable def err {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  SqTwistPlan.lam χ n - (1 / 2 : ℂ) *
    (χ n * (vonMangoldt n : ℂ) + χ n * ((ZMod.χ₄ n : ℤ) : ℂ) * (vonMangoldt n : ℂ))

lemma err_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : ¬ IsPrimePow n) :
    err χ n = 0 := by
  simp [err, SqTwistPlan.lam, vonMangoldt_apply, hn]

lemma err_pow {q : ℕ} (χ : DirichletCharacter ℂ q) (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    err χ (p ^ k) = if p = 2 then (1 / 2 : ℂ) * χ (p ^ k) * (Real.log p : ℂ)
      else if p % 4 = 3 ∧ Even k then χ (p ^ k) * (Real.log p : ℂ) else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hbase : err χ (p ^ k) =
      ((if p % 4 = 3 then (if Even k then 2 else 0) else 1 : ℝ) : ℂ) *
        χ (p ^ k) * (Real.log p : ℂ) - (1 / 2 : ℂ) *
      (χ (p ^ k) * (Real.log p : ℂ) +
        χ (p ^ k) * (((ZMod.χ₄ p : ℤ) ^ k : ℤ) : ℂ) * (Real.log p : ℂ)) := by
    simp only [err, SqTwistPlan.lam, hp.pow_minFac hk0, Nat.factorization_pow_self hp,
      vonMangoldt_apply_pow hk0, vonMangoldt_apply_prime hp, Nat.cast_pow, map_pow]
  rw [hbase]
  by_cases hp2 : p = 2
  · subst p
    have hv : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
    simp [hv, hk0]
    ring
  · have hodd := hp.eq_two_or_odd.resolve_left hp2
    have hm : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hm with hm | hm
    · rw [ZMod.χ₄_nat_one_mod_four hm]
      simp [hp2, hm]
      ring
    · rw [ZMod.χ₄_nat_three_mod_four hm]
      by_cases he : Even k
      · rw [he.neg_one_pow]
        simp [hp2, hm, he]
        ring
      · rw [neg_one_pow_eq_ite, if_neg he]
        simp [hp2, hm, he]

lemma sum_indicator_le (S U : Finset ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ n ∈ S, (if n ∈ U then c else 0) ≤ U.card * c := by
  classical
  rw [← sum_filter]
  calc
    _ ≤ ∑ n ∈ U, c := sum_le_sum_of_subset_of_nonneg (by intro n hn; exact (mem_filter.mp hn).2)
      (by intros; exact hc)
    _ = _ := by simp

lemma main : SqTwistPlan.LamSplit := by
  classical
  intro q χ t ht
  have ht0 : 0 ≤ t := by linarith
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN : 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr (by simpa using ht)
  let U2 := (Icc 1 (Nat.log 2 ⌊t⌋₊)).image (fun k => 2 ^ k)
  let US := (Icc 1 (Nat.sqrt ⌊t⌋₊)).image (fun m => m ^ 2)
  have hterm : ∀ n ∈ Icc 1 ⌊t⌋₊, ‖err χ n‖ ≤
      (if n ∈ U2 then Real.log 2 / 2 else 0) +
      (if n ∈ US then Real.log t / 2 else 0) := by
    intro n hn
    have hnN := (mem_Icc.mp hn).2
    by_cases hnpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hnpp
      rw [err_pow χ p k hp hk]
      by_cases hp2 : p = 2
      · subst p
        have hm : 2 ^ k ∈ U2 := mem_image.mpr
          ⟨k, mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le (by norm_num) hnN⟩, rfl⟩
        simp only [ite_true, if_pos hm, norm_mul, Nat.cast_ofNat]
        have hc := χ.norm_le_one ((2 ^ k : ℕ) : ZMod q)
        have hz : (0 : ℝ) ≤ if 2 ^ k ∈ US then Real.log t / 2 else 0 := by positivity
        rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog2]
        simp only [Nat.cast_pow, Nat.cast_ofNat] at hc
        nlinarith
      · rw [if_neg hp2]
        by_cases he : p % 4 = 3 ∧ Even k
        · rw [if_pos he]
          obtain ⟨j, hj⟩ := he.2
          have heq : p ^ k = (p ^ j) ^ 2 := by rw [hj, pow_add, pow_two]
          have hsm : p ^ j ∈ Icc 1 (Nat.sqrt ⌊t⌋₊) := by
            refine mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, ?_⟩
            apply Nat.le_sqrt'.mpr
            rwa [← heq]
          have hm : p ^ k ∈ US := mem_image.mpr ⟨p ^ j, hsm, heq.symm⟩
          rw [if_pos hm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_natCast_nonneg p)]
          have hkn : 2 ≤ k := by omega
          have hpt : (p : ℝ) ^ k ≤ t := (by exact_mod_cast hnN : (p : ℝ) ^ k ≤ (⌊t⌋₊ : ℝ)).trans (Nat.floor_le ht0)
          have hl := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) k) hpt
          rw [Real.log_pow] at hl
          have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hkn
          have hlogp := Real.log_natCast_nonneg p
          have hcp := χ.norm_le_one ((p ^ k : ℕ) : ZMod q)
          simp only [Nat.cast_pow] at hcp
          have hz : (0 : ℝ) ≤ if p ^ k ∈ U2 then Real.log 2 / 2 else 0 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hkR hlogp,
            mul_le_mul_of_nonneg_right hcp hlogp]
        · rw [if_neg he, norm_zero]
          positivity
    · rw [err_zero χ hnpp, norm_zero]
      positivity
  have hsum : ‖∑ n ∈ Icc 1 ⌊t⌋₊, err χ n‖ ≤
      U2.card * (Real.log 2 / 2) + US.card * (Real.log t / 2) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 ⌊t⌋₊, ‖err χ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 ⌊t⌋₊, ((if n ∈ U2 then Real.log 2 / 2 else 0) +
          (if n ∈ US then Real.log t / 2 else 0)) := sum_le_sum hterm
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (sum_indicator_le _ U2 _ (by positivity))
          (sum_indicator_le _ US _ (by positivity))
  have hU2 : U2.card ≤ Nat.log 2 ⌊t⌋₊ := (card_image_le).trans_eq (by simp)
  have hUS : US.card ≤ Nat.sqrt ⌊t⌋₊ := (card_image_le).trans_eq (by simp)
  have hlog : (Nat.log 2 ⌊t⌋₊ : ℝ) * Real.log 2 ≤ Real.log t := by
    have hh := Nat.pow_log_le_self 2 (by omega : ⌊t⌋₊ ≠ 0)
    have hreal : (2 : ℝ) ^ Nat.log 2 ⌊t⌋₊ ≤ t :=
      (by exact_mod_cast hh : (2 : ℝ) ^ Nat.log 2 ⌊t⌋₊ ≤ (⌊t⌋₊ : ℝ)).trans (Nat.floor_le ht0)
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hreal
  have hsqrt : (Nat.sqrt ⌊t⌋₊ : ℝ) ≤ Real.sqrt t := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) ht0).mpr
    exact (by exact_mod_cast Nat.sqrt_le' ⌊t⌋₊ : (Nat.sqrt ⌊t⌋₊ : ℝ) ^ 2 ≤ ⌊t⌋₊).trans (Nat.floor_le ht0)
  have hs1 : 1 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) ht0).mpr (by simpa using ht)
  have h2card : (U2.card : ℝ) * Real.log 2 ≤ Real.log t :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hU2) hlog2.le).trans hlog
  have hscard : (US.card : ℝ) ≤ Real.sqrt t := (by exact_mod_cast hUS : (US.card : ℝ) ≤ Nat.sqrt ⌊t⌋₊).trans hsqrt
  have hfinal : ‖∑ n ∈ Icc 1 ⌊t⌋₊, err χ n‖ ≤ Real.sqrt t * Real.log t := by
    nlinarith [mul_le_mul_of_nonneg_right hscard hL, mul_le_mul_of_nonneg_right hs1 hL]
  simpa only [err, sum_sub_distrib, ← mul_sum, sum_add_distrib] using hfinal
end T3Split1395
