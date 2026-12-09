import Mathlib

namespace JointError1129

theorem error_identity (L y K : Real) (hL : Not (L = 0)) :
  (K*L)*(y/L^10)*(2*L)^6 = 64*K*y/L^3 := by
  field_simp <;> ring

end JointError1129
