import Mathlib
namespace OmTwistCert1599

lemma half_exponent (b e : Real) (h : 2 * b * e = 1) : e * b = 1 / 2 := by
  have cert : e * b - 1 / 2 = (2 * b * e - 1) / 2 := by ring
  rw [h] at cert
  linarith

lemma product_absorb (s k w x : Real) (h : s * s = x) :
    (s * k) * (s * w) = k * x * w := by
  have cert : (s * k) * (s * w) = k * (s * s) * w := by ring
  rw [h] at cert
  exact cert

end OmTwistCert1599
