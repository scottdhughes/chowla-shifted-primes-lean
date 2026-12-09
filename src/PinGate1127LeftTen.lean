import CramerPins

/-! Gate proof of the frozen statement `CramerPins.LeftTen` (node n51).
Imports the frozen `CramerPins` by name; no definition is restated. -/

namespace PinGate1127LeftTen

open Finset

lemma cZ3 : Rough.cZ 3 = 3 := by
  have hf : ⌊(3 : ℝ)⌋₊ = 3 := by simp
  have hs : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num

lemma lw3_1 : Cof2.Lw 3 1 = 3 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp
lemma lw3_2 : Cof2.Lw 3 2 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_3 : Cof2.Lw 3 3 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors]
lemma lw3_4 : Cof2.Lw 3 4 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_5 : Cof2.Lw 3 5 = 3 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_6 : Cof2.Lw 3 6 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_7 : Cof2.Lw 3 7 = 3 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_8 : Cof2.Lw 3 8 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num
lemma lw3_9 : Cof2.Lw 3 9 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors]
lemma lw3_10 : Cof2.Lw 3 10 = 0 := by unfold Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num

lemma log210_lt : Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 < 9 := by
  have h : Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 = Real.log 210 := by
    rw [← Real.log_mul, ← Real.log_mul, ← Real.log_mul] <;> norm_num
  rw [h, Real.log_lt_iff_lt_exp (by norm_num)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h9]
  calc (210 : ℝ) < 2 ^ 9 := by norm_num
    _ ≤ Real.exp 1 ^ 9 := by gcongr

lemma icc10 : Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
lemma pr10 : (Icc 1 10).filter Nat.Prime = ({2, 3, 5, 7} : Finset ℕ) := by decide

theorem leftTen : CramerPins.LeftTen := by
  intro x fa ν f w hx hfa hν hw hf
  subst hx hfa hν hw hf
  have fl : ⌊(10 : ℝ)⌋₊ = 10 := by simp
  have hS : ∑ p ∈ (Icc 1 ⌊(10 : ℝ)⌋₊).filter Nat.Prime,
      ((Real.log (p : ℝ) : ℝ) : ℂ) * Mob.atInt (fun _ : ℕ => (1 : ℂ)) (((1 : ℕ) : ℤ) * (p : ℤ) + 1) =
      ((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 : ℝ) : ℂ) := by
    rw [fl, pr10]; simp [Finset.sum_insert, Mob.atInt]; push_cast; ring
  have hM : ∑ n ∈ Icc 1 ⌊(10 : ℝ)⌋₊,
      ((Cof2.Lw 3 n : ℝ) : ℂ) * Mob.atInt (fun _ : ℕ => (1 : ℂ)) (((1 : ℕ) : ℤ) * (n : ℤ) + 1) = 9 := by
    rw [fl, icc10]
    simp [Finset.sum_insert, Mob.atInt, lw3_1, lw3_2, lw3_3, lw3_4, lw3_5, lw3_6, lw3_7, lw3_8, lw3_9, lw3_10]
    norm_num
  refine ⟨hS, hM, ?_⟩
  rw [hS, hM]
  have e : ((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 : ℝ) : ℂ) - 9 =
      (((Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7) - 9 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [log210_lt])]
  ring

end PinGate1127LeftTen
