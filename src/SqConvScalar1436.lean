import Mathlib
namespace SqConvScalar1436
theorem denominator_identity (x : Real) : 3 * (x - 2) - x = 2*(-3 + x) := by ring
theorem denominator_bound (x : Real) (hx : 3 <= x) : 1 / (x - 2) <= 3 / x := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  have h := denominator_identity x
  have hn : 0 <= 2 * (x - 3) := mul_nonneg (by norm_num) (by linarith)
  linarith
end SqConvScalar1436
