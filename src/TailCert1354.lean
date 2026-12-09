import Mathlib

namespace TailCert1354

lemma identity (p a : ℝ) :
    6*(p-1)-a*p = p*(3-a)+3*(p-2) := by ring

lemma local_bound (p a : ℝ) (hp : 2 ≤ p) (ha : a ≤ 3) :
    a/(p-1) ≤ 6/p := by
  apply (div_le_div_iff₀ (by linarith : 0 < p-1) (by linarith : 0 < p)).mpr
  have h1 : 0 ≤ p*(3-a) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 3*(p-2) := mul_nonneg (by norm_num) (by linarith)
  have hi := identity p a
  linarith

end TailCert1354
