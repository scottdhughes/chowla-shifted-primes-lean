import CramerPins

/-! Gate proof of the frozen statement `CramerPins.OddMultD` (node n52).
Imports the frozen `CramerPins` by name; no definition is restated. -/

namespace PinGate1127OddMultD

theorem oddMultD : CramerPins.OddMultD := by
  refine ⟨by simp, ?_, ?_⟩
  · intro m n _
    rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
    · have : ¬ (m * n) % 2 = 1 := by
        rw [Nat.mul_mod]; rw [Nat.even_iff.mp hm]; simp
      simp [Nat.even_iff.mp hm, Nat.even_iff.mp hn, this]
    · have : ¬ (m * n) % 2 = 1 := by
        rw [Nat.mul_mod]; rw [Nat.even_iff.mp hm]; simp
      simp [Nat.even_iff.mp hm, Nat.odd_iff.mp hn, this]
    · have : ¬ (m * n) % 2 = 1 := by
        rw [Nat.mul_mod]; rw [Nat.even_iff.mp hn]; simp
      simp [Nat.odd_iff.mp hm, Nat.even_iff.mp hn, this]
    · have : (m * n) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.odd_iff.mp hm, Nat.odd_iff.mp hn]
      simp [Nat.odd_iff.mp hm, Nat.odd_iff.mp hn, this]
  · intro n
    dsimp only
    split_ifs <;> simp

end PinGate1127OddMultD
