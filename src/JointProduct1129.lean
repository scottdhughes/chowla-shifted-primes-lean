import Mathlib

namespace JointProduct1129

theorem certificate (t : Real) : (1-t)*(1-t) - (1-2*t) = t^2 := by ring

theorem factor_le (t : Real) : 1-2*t <= (1-t)*(1-t) := by
  have h := sq_nonneg t
  nlinarith [certificate t]

end JointProduct1129
