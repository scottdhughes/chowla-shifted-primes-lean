import CramerPins

/-! Gate proof of the frozen statement `CramerPins.OddSums` (node n54).
Imports the frozen `CramerPins` by name; no definition is restated. -/

namespace PinGate1127OddSums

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

lemma icc10 : Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide
lemma pr10 : (Icc 1 10).filter Nat.Prime = ({2, 3, 5, 7} : Finset ℕ) := by decide

theorem oddSums : CramerPins.OddSums := by
  intro x fa ν f w hx hfa hν hw hf
  subst hx hfa hν hw hf
  have fl : ⌊(10 : ℝ)⌋₊ = 10 := by simp
  rw [fl, pr10, icc10]
  constructor
  · simp [Finset.sum_insert, Mob.atInt]
  · simp [Finset.sum_insert, Mob.atInt, lw3_1, lw3_2, lw3_3, lw3_4, lw3_5, lw3_6, lw3_7, lw3_8, lw3_9, lw3_10]

end PinGate1127OddSums
