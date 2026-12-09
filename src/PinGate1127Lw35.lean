import CramerPins

/-! Gate proof of the frozen statement `CramerPins.Lw35` (node n46).
Imports the frozen `CramerPins` by name; no definition is restated. -/

namespace PinGate1127Lw35

open Finset

lemma cZ3 : Rough.cZ 3 = 3 := by
  have hf : ⌊(3 : ℝ)⌋₊ = 3 := by simp
  have hs : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num

theorem lw35 : CramerPins.Lw35 := by
  unfold CramerPins.Lw35 Cof2.Lw ArcsMS.RZ; rw [cZ3]; simp [Nat.primeFactors] <;> norm_num

end PinGate1127Lw35
