import Mathlib

namespace OmMarkedCofAlgebra1600

theorem tail_exponent (A : ℝ) : -(A + 1) + (A + 2) = 1 := by ring

theorem count_exponent (A : ℝ) : 1 + -(A + 1) = -A := by ring

theorem little_o_multiplier (M R : ℝ) (hM : M ≠ 0) :
    M * ((3 * M)⁻¹ * R) = R / 3 := by
  field_simp [hM]
  <;> ring

end OmMarkedCofAlgebra1600
