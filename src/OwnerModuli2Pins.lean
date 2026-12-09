import Moduli2Defs

/-! Audit proofs of the pins of `Moduli2Defs` (Moduli2). -/

namespace OwnerModuli2Pins

open Finset Moduli2

lemma lf_zero_19 : LargeFactor 0 19 := by
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  rw [Real.rpow_zero, Real.exp_neg]
  push_cast
  have h := Real.exp_one_gt_d9
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]
  linarith

lemma lf_zero_11 : LargeFactor 0 11 := by
  refine ⟨13, by norm_num, by norm_num, ?_⟩
  rw [Real.rpow_zero, Real.exp_neg]
  push_cast
  have h := Real.exp_one_gt_d9
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]
  linarith

lemma not_lf_zero_23 : ¬ LargeFactor 0 23 := by
  rintro ⟨q, hq, hdvd, hle⟩
  have h5 : q ∣ 5 := hq.dvd_of_dvd_pow (show q ∣ 5 ^ 2 by simpa using hdvd)
  have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
  subst hq5
  rw [Real.rpow_zero, Real.exp_neg] at hle
  push_cast at hle
  have h := Real.exp_one_lt_d9
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)] at hle
  linarith

lemma lf_one_23 : LargeFactor 1 23 := by
  refine ⟨5, by norm_num, by norm_num, ?_⟩
  rw [Real.rpow_one, Real.exp_neg]
  push_cast
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 23)]
  norm_num

lemma lf_tight : LargeFactor (Real.log (Real.log (7 / 3)) / Real.log (Real.log 7)) 7 := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have h7 : (1 : ℝ) < Real.log 7 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hl7 : 0 < Real.log 7 := by linarith
  have hll : Real.log (Real.log 7) ≠ 0 := (Real.log_pos h7).ne'
  have hl73 : 0 < Real.log (7 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hpow : Real.log 7 ^ (Real.log (Real.log (7 / 3)) / Real.log (Real.log 7)) = Real.log (7 / 3) := by
    rw [Real.rpow_def_of_pos hl7, mul_div_cancel₀ _ hll, Real.exp_log hl73]
  push_cast
  rw [hpow, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 7 / 3)]
  norm_num

theorem factorPin : FactorPin := ⟨lf_zero_19, lf_zero_11, not_lf_zero_23, lf_one_23, lf_tight⟩

lemma floor_19 : ⌊(19 : ℝ)⌋₊ = 19 := by
  exact_mod_cast Nat.floor_natCast (R := ℝ) 19

lemma floor_37_half : ⌊(37 / 2 : ℝ)⌋₊ = 18 := by
  rw [Nat.floor_eq_iff (by norm_num)]
  constructor <;> norm_num

theorem goodPin : GoodPin := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [good, mem_filter, mem_Icc, floor_19]
    exact ⟨⟨by norm_num, le_refl _⟩, by norm_num, lf_zero_19⟩
  · simp only [good, mem_filter, mem_Icc, floor_37_half]
    rintro ⟨⟨_, h⟩, _⟩
    omega
  · simp only [good, mem_filter]
    rintro ⟨_, hp, _⟩
    exact absurd hp (by norm_num)
  · simp only [good, mem_filter]
    rintro ⟨_, _, h⟩
    exact not_lf_zero_23 h

end OwnerModuli2Pins
