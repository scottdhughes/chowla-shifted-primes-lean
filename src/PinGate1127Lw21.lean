import CramerPins

/-! Gate proof of the frozen statement `CramerPins.Lw21` (node n41).
Imports the frozen `CramerPins` by name; no definition is restated. -/

namespace PinGate1127Lw21

open Finset

lemma cZ2 : Rough.cZ 2 = 2 := by
  have hf : ⌊(2 : ℝ)⌋₊ = 2 := by simp
  have hs : (Icc 1 2).filter Nat.Prime = {2} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num

theorem lw21 : CramerPins.Lw21 := by unfold CramerPins.Lw21 Cof2.Lw ArcsMS.RZ; rw [cZ2]; simp

end PinGate1127Lw21
