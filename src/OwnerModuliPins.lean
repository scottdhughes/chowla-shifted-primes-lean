import ModuliDefs

/-! Audit proofs of the pins of `ModuliDefs` (Moduli). -/

namespace OwnerModuliPins

open Finset Moduli

lemma not_good_one (b : ℤ) : ¬ Good b 1 1 := by
  rintro ⟨p, _, _, h1, h2⟩
  simp only [Nat.cast_one, Real.log_one, one_mul] at h1 h2
  rw [Real.zero_rpow one_ne_zero, Real.exp_zero] at h2
  linarith

lemma not_good_two_two (κ : ℝ) : ¬ Good 2 κ 2 := by
  rintro ⟨p, hp, hmod, hlt, _⟩
  have h0 : (p : ℤ) % 2 = 0 := by
    have := hmod
    unfold Int.ModEq at this
    simpa using this
  have hdvd : 2 ∣ p := by omega
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 hdvd) with h | h
  · omega
  · subst h
    norm_num at hlt

lemma good_one_one_two : Good 1 1 2 := by
  refine ⟨3, by norm_num, by decide, by norm_num, ?_⟩
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_one]
  push_cast
  rw [Real.exp_log h2]
  norm_num

lemma good_neg : Good (-1) 1 3 := by
  refine ⟨5, by norm_num, by decide, by norm_num, ?_⟩
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [Real.rpow_one]
  push_cast
  rw [Real.exp_log h3]
  norm_num

lemma good_upper_end : Good 1 (Real.log (Real.log (3 / 2)) / Real.log (Real.log 2)) 2 := by
  refine ⟨3, by norm_num, by decide, by norm_num, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hll : Real.log (Real.log 2) ≠ 0 := (Real.log_neg hl2 hl2').ne
  have hl32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hpow : Real.log 2 ^ (Real.log (Real.log (3 / 2)) / Real.log (Real.log 2)) = Real.log (3 / 2) := by
    rw [Real.rpow_def_of_pos hl2, mul_div_cancel₀ _ hll, Real.exp_log hl32]
  push_cast
  rw [hpow, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
  norm_num

theorem goodPin : GoodPin :=
  ⟨good_one_one_two, not_good_one 1, not_good_two_two, good_upper_end, good_neg⟩

lemma floor_two : ⌊(2 : ℝ)⌋₊ = 2 := by
  exact_mod_cast Nat.floor_natCast (R := ℝ) 2

theorem excPin : ExcPin := by
  classical
  refine ⟨?_, ?_, not_good_two_two 1⟩
  · ext h
    simp only [exc, mem_filter, mem_Icc, floor_two, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, hg⟩
      interval_cases h
      · rfl
      · exact absurd good_one_one_two hg
    · rintro rfl
      exact ⟨⟨le_refl _, by norm_num⟩, by decide, not_good_one 1⟩
  · ext h
    simp only [exc, mem_filter, mem_Icc, floor_two, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc, _⟩
      interval_cases h
      · rfl
      · exact absurd hc (by decide)
    · rintro rfl
      exact ⟨⟨le_refl _, by norm_num⟩, by decide, not_good_one 2⟩

end OwnerModuliPins
