import CramerPins

/-! Gate proof of the frozen statement `CramerPins.DefsPins` (node n56).
Imports the frozen `CramerPins` by name; no definition is restated. -/

namespace PinGate1127Defs

open Finset

lemma cZ3 : Rough.cZ 3 = 3 := by
  have hf : ⌊(3 : ℝ)⌋₊ = 3 := by simp
  have hs : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num

lemma cZ52 : Rough.cZ (5 / 2) = 2 := by
  have hf : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hs : (Icc 1 2).filter Nat.Prime = {2} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num

lemma lw3_2 : Cof2.Lw 3 2 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_3 : Cof2.Lw 3 3 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors]
lemma lw3_4 : Cof2.Lw 3 4 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_5 : Cof2.Lw 3 5 = 3 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_6 : Cof2.Lw 3 6 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_7 : Cof2.Lw 3 7 = 3 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_8 : Cof2.Lw 3 8 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_9 : Cof2.Lw 3 9 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors]
lemma lw3_10 : Cof2.Lw 3 10 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_11 : Cof2.Lw 3 11 = 3 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num

lemma log2310_lt : Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 < 9 := by
  have h : Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 = Real.log 2310 := by
    rw [← Real.log_mul, ← Real.log_mul, ← Real.log_mul, ← Real.log_mul] <;> norm_num
  rw [h, Real.log_lt_iff_lt_exp (by norm_num)]
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h9]
  calc (2310 : ℝ) < 2.7 ^ 9 := by norm_num
    _ ≤ Real.exp 1 ^ 9 := by gcongr

lemma icc11 : Icc 1 11 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) := by decide
lemma pr11 : (Icc 1 11).filter Nat.Prime = ({2, 3, 5, 7, 11} : Finset ℕ) := by decide

theorem defsPins : CramerPins.DefsPins := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f m hm; unfold Mob.atInt; simp; omega
  · intro f n hn; unfold Mob.atInt; simp; omega
  · exact ⟨rfl, fun _ _ _ => by simp, fun _ => by simp⟩
  · refine ⟨by simp, fun m n hmn => ?_, fun n => ?_⟩
    · have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn
      simp [this]
    · rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · have h2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have h4 : ArithmeticFunction.moebius 4 = 0 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
        ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
      norm_num
    rw [h2, h4]; norm_num
  · intro h
    have := h.2.2 2
    norm_num at this
  · intro h
    have := h.2.1 2 3 (by norm_num)
    norm_num at this
  · unfold Cof2.Lw ArcsMS.RZ; rw [cZ52]; simp [Nat.primeFactors] <;> norm_num
  · exact lw3_3
  · intro x hx; subst hx
    rw [show ⌊(21 / 2 : ℝ)⌋₊ = 10 by rw [Nat.floor_eq_iff (by norm_num)]; norm_num]
  · intro x fa ν f w hx hfa hν hw hf
    subst hx hfa hν hw hf
    have fl : ⌊(11 : ℝ)⌋₊ = 11 := by simp
    have hS : ∑ p ∈ (Icc 1 ⌊(11 : ℝ)⌋₊).filter Nat.Prime,
        ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt (fun _ : ℕ => (1 : ℂ)) (((2 : ℕ) : ℤ) * (p : ℤ) + -2) =
        ((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 : ℝ) : ℂ) := by
      rw [fl, pr11]; simp [Finset.sum_insert, Mob.atInt]; push_cast; ring
    have hM : ∑ n ∈ Icc 1 ⌊(11 : ℝ)⌋₊,
        ((Cof2.Lw 3 n : ℝ) : ℂ) * Mob.atInt (fun _ : ℕ => (1 : ℂ)) (((2 : ℕ) : ℤ) * (n : ℤ) + -2) = 9 := by
      rw [fl, icc11]
      simp [Finset.sum_insert, Mob.atInt, lw3_2, lw3_3, lw3_4, lw3_5, lw3_6, lw3_7, lw3_8, lw3_9, lw3_10,
        lw3_11]
      norm_num
    refine ⟨hS, hM, ?_⟩
    rw [hS, hM]
    have e : ((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11 : ℝ) : ℂ) - 9 =
        (((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 11) - 9 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [log2310_lt])]
    ring

end PinGate1127Defs
