import Moduli2Plan

namespace PlanPinGate1525

open Finset Moduli2Plan

lemma floor20 : ⌊(2 : ℝ) * 10⌋₊ = 20 := by
  rw [show (2 : ℝ) * 10 = ((20 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]

lemma floor26 : ⌊(2 : ℝ) * 13⌋₊ = 26 := by
  rw [show (2 : ℝ) * 13 = ((26 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]

lemma floor19 : ⌊(2 : ℝ) * (19 / 2)⌋₊ = 19 := by
  rw [show (2 : ℝ) * (19 / 2) = ((19 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]

lemma floor21 : ⌊(2 : ℝ) * (21 / 2)⌋₊ = 21 := by
  rw [show (2 : ℝ) * (21 / 2) = ((21 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]

theorem planPin : PlanPin := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · ext h
    simp only [hPrimes, shift, floor26, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hlo, hhi⟩
      push_cast at hlo hhi
      have a1 : 5 < h := by exact_mod_cast (show (5 : ℝ) < h by linarith)
      have a2 : h < 10 := by exact_mod_cast (show (h : ℝ) < 10 by linarith)
      interval_cases h <;> revert hp <;> norm_num
    · rintro rfl
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩ <;> push_cast <;> norm_num
  · ext h
    simp only [hPrimes, shift, floor20, mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hlo, hhi⟩
      push_cast at hlo hhi
      have a1 : 4 < h := by exact_mod_cast (show (4 : ℝ) < h by linarith)
      have a2 : h < 8 := by exact_mod_cast (show (h : ℝ) < 8 by linarith)
      interval_cases h <;> revert hp <;> norm_num
    · rintro (rfl | rfl) <;> refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩ <;> push_cast <;> norm_num
  · ext h
    simp only [hPrimes, shift, floor19, mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hlo, hhi⟩
      push_cast at hlo hhi
      have a1 : 3 < h := by exact_mod_cast (show (3 : ℝ) < h by linarith)
      have a2 : h < 8 := by exact_mod_cast (show (h : ℝ) < 8 by linarith)
      interval_cases h <;> revert hp <;> norm_num
    · rintro (rfl | rfl) <;> refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩ <;> push_cast <;> norm_num
  · ext h
    simp only [hPrimes, shift, floor21, mem_filter, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hlo, hhi⟩
      push_cast at hlo hhi
      have a1 : 12 < h := by exact_mod_cast (show (12 : ℝ) < h by linarith)
      interval_cases h <;> revert hp <;> norm_num
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩ <;>
        push_cast <;> norm_num

end PlanPinGate1525
