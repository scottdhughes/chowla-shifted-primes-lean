import ModuliLowDefs

/-! Audit proofs of the pins of `BVDefs` and `ModuliLowDefs` (ModuliLow). -/

namespace OwnerModuliLowPins

open Finset

/-! ## `BV.PiPin` -/

lemma floor_nat (n : ℕ) : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n

lemma floor_23_half : ⌊(23 / 2 : ℝ)⌋₊ = 11 := by
  rw [Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num

lemma floor_21_half : ⌊(21 / 2 : ℝ)⌋₊ = 10 := by
  rw [Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num

lemma floor_neg_one : ⌊(-1 : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos (by norm_num)

theorem piPin : BV.PiPin := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ⌊(20 : ℝ)⌋₊ = 20 := by exact_mod_cast floor_nat 20
    unfold BV.piAP; rw [h]
    have : ((Icc 1 20).filter fun p : ℕ => p.Prime ∧ p % 4 = 1 % 4).card = 3 := by decide
    rw [this]; norm_num
  · have h : ⌊(10 : ℝ)⌋₊ = 10 := by exact_mod_cast floor_nat 10
    unfold BV.piAP; rw [h]
    have : ((Icc 1 10).filter fun p : ℕ => p.Prime ∧ p % 1 = 1 % 1).card = 4 := by decide
    rw [this]; norm_num
  · have h : ⌊(2 : ℝ)⌋₊ = 2 := by exact_mod_cast floor_nat 2
    unfold BV.piAP; rw [h]
    have : ((Icc 1 2).filter fun p : ℕ => p.Prime ∧ p % 3 = 2 % 3).card = 1 := by decide
    rw [this]; norm_num
  · unfold BV.piAP; rw [floor_23_half]
    have : ((Icc 1 11).filter fun p : ℕ => p.Prime ∧ p % 3 = 5 % 3).card = 3 := by decide
    rw [this]; norm_num
  · unfold BV.piAP; rw [floor_21_half]
    have : ((Icc 1 10).filter fun p : ℕ => p.Prime ∧ p % 1 = 1 % 1).card = 4 := by decide
    rw [this]; norm_num
  · unfold BV.piAP; rw [floor_neg_one]; simp

/-! ## Logarithms -/

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log2_gt : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
lemma log2_lt : Real.log 2 < (0.6932 : ℝ) := by have := Real.log_two_lt_d9; linarith

lemma log4 : Real.log 4 = 2 * Real.log 2 := by
  have : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [this, Real.log_pow]; norm_num

lemma log4_gt_one : 1 < Real.log 4 := by rw [log4]; have := log2_gt; linarith
lemma log4_pos : 0 < Real.log 4 := by have := log4_gt_one; linarith
lemma loglog4_ne : Real.log (Real.log 4) ≠ 0 := (Real.log_pos log4_gt_one).ne'

/-- `2.66 < (log 4)^3 < 2.67`. -/
lemma log4_cube : (2.66 : ℝ) < Real.log 4 ^ 3 ∧ Real.log 4 ^ 3 < (2.67 : ℝ) := by
  rw [log4]
  have h1 := log2_gt; have h2 := log2_lt
  have a : (0.693 : ℝ) ^ 3 < Real.log 2 ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have b : Real.log 2 ^ 3 < (0.6932 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 log2_pos.le (by norm_num)
  constructor
  · have : (2 * Real.log 2) ^ 3 = 8 * Real.log 2 ^ 3 := by ring
    rw [this]; norm_num at a ⊢; linarith
  · have : (2 * Real.log 2) ^ 3 = 8 * Real.log 2 ^ 3 := by ring
    rw [this]; norm_num at b ⊢; linarith

/-- `(log 4)^(log N / log log 4) = N` for `N > 0`. -/
lemma log4_rpow (N : ℝ) (hN : 0 < N) : Real.log 4 ^ (Real.log N / Real.log (Real.log 4)) = N := by
  rw [Real.rpow_def_of_pos log4_pos, mul_div_cancel₀ _ loglog4_ne, Real.exp_log hN]

lemma log2_rpow : Real.log 2 ^ (Real.log (3 / 2) / Real.log (Real.log 2)) = 3 / 2 := by
  have hl2' : Real.log 2 < 1 := by have := log2_lt; linarith
  have hll : Real.log (Real.log 2) ≠ 0 := (Real.log_neg log2_pos hl2').ne
  rw [Real.rpow_def_of_pos log2_pos, mul_div_cancel₀ _ hll, Real.exp_log (by norm_num)]

/-! ## Floors of the ranges -/

lemma floor_a : ⌊((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ^ (Real.log (3 / 2) / Real.log (Real.log 2))⌋₊ = 3 := by
  push_cast; rw [log2_rpow]
  have : (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) := by norm_num
  rw [this]; exact Nat.floor_natCast 3

lemma floor_b : ⌊((4 : ℕ) : ℝ) * Real.log ((4 : ℕ) : ℝ) ^ (Real.log 3 / Real.log (Real.log 4))⌋₊ = 12 := by
  push_cast; rw [log4_rpow 3 (by norm_num)]
  have : (4 : ℝ) * 3 = ((12 : ℕ) : ℝ) := by norm_num
  rw [this]; exact Nat.floor_natCast 12

lemma floor_c : ⌊((4 : ℕ) : ℝ) * Real.log ((4 : ℕ) : ℝ) ^ (Real.log 2 / Real.log (Real.log 4))⌋₊ = 8 := by
  push_cast; rw [log4_rpow 2 (by norm_num)]
  have : (4 : ℝ) * 2 = ((8 : ℕ) : ℝ) := by norm_num
  rw [this]; exact Nat.floor_natCast 8

lemma rpow_three (y : ℝ) : y ^ (3 : ℝ) = y ^ 3 := by
  have : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [this, Real.rpow_natCast]

lemma floor_d4 : ⌊((4 : ℕ) : ℝ) * Real.log ((4 : ℕ) : ℝ) ^ (3 : ℝ)⌋₊ = 10 := by
  push_cast; rw [rpow_three]
  have h := log4_cube
  rw [Nat.floor_eq_iff (by nlinarith [h.1])]
  constructor <;> norm_num <;> nlinarith [h.1, h.2]

lemma floor_d2 : ⌊((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ^ (3 : ℝ)⌋₊ = 0 := by
  push_cast; rw [rpow_three]
  have h1 := log2_lt
  have b : Real.log 2 ^ 3 < (0.6932 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 log2_pos.le (by norm_num)
  rw [Nat.floor_eq_zero]; norm_num at b ⊢; linarith

lemma floor_d1 : ⌊((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ) ^ (3 : ℝ)⌋₊ = 0 := by
  simp

/-! ## `cnt` -/

lemma cnt_eq (b : ℤ) (Cs : ℝ) (h N : ℕ) (hN : ⌊(h : ℝ) * Real.log (h : ℝ) ^ Cs⌋₊ = N) :
    ModuliLow.cnt b Cs h =
      ((Icc 1 N).filter fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ b [ZMOD (h : ℤ)] ∧ h < p).card := by
  unfold ModuliLow.cnt; rw [hN]

lemma cnt_a1 : ModuliLow.cnt 1 (Real.log (3 / 2) / Real.log (Real.log 2)) 2 = 1 := by
  rw [cnt_eq _ _ _ 3 floor_a]; decide
lemma cnt_a2 : ModuliLow.cnt 2 (Real.log (3 / 2) / Real.log (Real.log 2)) 2 = 0 := by
  rw [cnt_eq _ _ _ 3 floor_a]; decide
lemma cnt_b3 : ModuliLow.cnt 3 (Real.log 3 / Real.log (Real.log 4)) 4 = 2 := by
  rw [cnt_eq _ _ _ 12 floor_b]; decide
lemma cnt_b1 : ModuliLow.cnt 1 (Real.log 3 / Real.log (Real.log 4)) 4 = 1 := by
  rw [cnt_eq _ _ _ 12 floor_b]; decide
lemma cnt_bneg : ModuliLow.cnt (-1) (Real.log 3 / Real.log (Real.log 4)) 4 = 2 := by
  rw [cnt_eq _ _ _ 12 floor_b]; decide
lemma cnt_c3 : ModuliLow.cnt 3 (Real.log 2 / Real.log (Real.log 4)) 4 = 1 := by
  rw [cnt_eq _ _ _ 8 floor_c]; decide
lemma cnt_d4 : ModuliLow.cnt 3 3 4 = 1 := by
  rw [cnt_eq _ _ _ 10 floor_d4]; decide
lemma cnt_d2 : ModuliLow.cnt 3 3 2 = 0 := by
  rw [cnt_eq _ _ _ 0 floor_d2]; decide
lemma cnt_d1 : ModuliLow.cnt 3 3 1 = 0 := by
  rw [cnt_eq _ _ _ 0 floor_d1]; decide

theorem cntPin : ModuliLow.CntPin := ⟨cnt_a1, cnt_a2, cnt_b3, cnt_b1, cnt_bneg, cnt_d4⟩

/-! ## `exc` -/

lemma thr_three (h : ℕ) : Real.log (h : ℝ) ^ ((3 : ℝ) - 3) = 1 := by
  rw [sub_self, Real.rpow_zero]

lemma floor_four : ⌊(4 : ℝ)⌋₊ = 4 := by exact_mod_cast floor_nat 4
lemma floor_3_half : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (by norm_num)]; constructor <;> norm_num

lemma exc_d : ModuliLow.exc 3 3 4 = {1, 2} := by
  classical
  ext h
  simp only [ModuliLow.exc, mem_filter, mem_Icc, floor_four, mem_insert, mem_singleton, thr_three]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc, hlt⟩
    interval_cases h
    · left; rfl
    · right; rfl
    · exact absurd hc (by decide)
    · rw [cnt_d4] at hlt; norm_num at hlt
  · rintro (rfl | rfl)
    · exact ⟨⟨le_refl _, by norm_num⟩, by decide, by rw [cnt_d1]; norm_num⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by decide, by rw [cnt_d2]; norm_num⟩

lemma exc_d' : ModuliLow.exc 3 3 (3 / 2) = {1} := by
  classical
  ext h
  simp only [ModuliLow.exc, mem_filter, mem_Icc, floor_3_half, mem_singleton, thr_three]
  constructor
  · rintro ⟨⟨h1, h2⟩, _, _⟩; omega
  · rintro rfl
    exact ⟨⟨le_refl _, le_refl _⟩, by decide, by rw [cnt_d1]; norm_num⟩

/-- `(log 4)^(log N / log log 4 - 3) = N / (log 4)^3`. -/
lemma thr_log4 (N : ℝ) (hN : 0 < N) :
    Real.log ((4 : ℕ) : ℝ) ^ (Real.log N / Real.log (Real.log 4) - 3) = N / Real.log 4 ^ 3 := by
  push_cast
  rw [Real.rpow_sub log4_pos, log4_rpow N hN, rpow_three]

lemma exc_e : 4 ∈ ModuliLow.exc 1 (Real.log 3 / Real.log (Real.log 4)) 4 := by
  classical
  simp only [ModuliLow.exc, mem_filter, mem_Icc, floor_four]
  refine ⟨⟨by norm_num, le_refl _⟩, by decide, ?_⟩
  rw [cnt_b1, thr_log4 3 (by norm_num)]
  have h := log4_cube
  rw [Nat.cast_one, lt_div_iff₀ (by linarith [h.1])]
  linarith [h.2]

lemma exc_f : 4 ∉ ModuliLow.exc 3 (Real.log 2 / Real.log (Real.log 4)) 4 := by
  classical
  simp only [ModuliLow.exc, mem_filter, mem_Icc, floor_four, not_and, not_lt]
  intro _ _
  rw [cnt_c3, thr_log4 2 (by norm_num)]
  have h := log4_cube
  rw [Nat.cast_one, div_le_one (by linarith [h.1])]
  linarith [h.1]

lemma floor_two : ⌊(2 : ℝ)⌋₊ = 2 := by exact_mod_cast floor_nat 2
lemma floor_three : ⌊(3 : ℝ)⌋₊ = 3 := by exact_mod_cast floor_nat 3

lemma exc_d2 : ModuliLow.exc 3 3 2 = {1, 2} := by
  classical
  ext h
  simp only [ModuliLow.exc, mem_filter, mem_Icc, floor_two, mem_insert, mem_singleton, thr_three]
  constructor
  · rintro ⟨⟨h1, h2⟩, _, _⟩; omega
  · rintro (rfl | rfl)
    · exact ⟨⟨le_refl _, by norm_num⟩, by decide, by rw [cnt_d1]; norm_num⟩
    · exact ⟨⟨by norm_num, le_refl _⟩, by decide, by rw [cnt_d2]; norm_num⟩

lemma exc_g : 2 ∈ ModuliLow.exc 1 (Real.log (3 / 2) / Real.log (Real.log 2)) 3 := by
  classical
  simp only [ModuliLow.exc, mem_filter, mem_Icc, floor_three]
  refine ⟨⟨by norm_num, by norm_num⟩, by decide, ?_⟩
  rw [cnt_a1]
  push_cast
  rw [Real.rpow_sub log2_pos, log2_rpow, rpow_three]
  have h1 := log2_lt
  have b : Real.log 2 ^ 3 < (0.6932 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 log2_pos.le (by norm_num)
  have hpos : 0 < Real.log 2 ^ 3 := pow_pos log2_pos 3
  rw [lt_div_iff₀ hpos]
  norm_num at b ⊢; linarith

theorem excPin : ModuliLow.ExcPin := ⟨exc_d, exc_d2, exc_d', exc_e, exc_f, exc_g⟩

end OwnerModuliLowPins
