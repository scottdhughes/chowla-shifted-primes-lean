import Mathlib

namespace SharpRoughRest1555
/-- Exact nonnegative certificate, found by Wolfram and checked by ring. -/
lemma square_certificate (C t : ℝ) (hC : 0 ≤ C)
    (ht : 1 ≤ t) (h8 : 8*C ≤ t) : 4*C*(t+1) ≤ t^2 := by
  have hid : t^2 - 4*C*(t+1) = t*(t-8*C) + 4*C*(t-1) := by ring
  have h1 : 0 ≤ t*(t-8*C) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 4*C*(t-1) := mul_nonneg (by positivity) (by linarith)
  linarith

end SharpRoughRest1555
