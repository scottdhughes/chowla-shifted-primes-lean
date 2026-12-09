import Mathlib
namespace SqUnmarkedCert1434
theorem combined (t : Real) (ht : Not (t - 1 = 0)) :
    t / (t-1) * (1-1/(t-1)) = 1-1/(t-1)^2 := by
  field_simp [ht]
  <;> ring
end SqUnmarkedCert1434
