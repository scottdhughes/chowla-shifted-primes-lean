import Mathlib

namespace ModuliLowCertificates1539

/-- Factorization obtained by Wolfram; the identity is checked by ring. -/
lemma error_polynomial (c T w E K : Real)
    (h : 0 <= T*w^2*(c*w-160*E*K)) :
    E*(K*w)*(5*T)*(32*w) <= c*T*w^3 := by
  have hid : c*T*w^3-E*(K*w)*(5*T)*(32*w) =
      T*w^2*(c*w-160*E*K) := by ring
  linarith

/-- Exact coefficient normalization; no nonzero hypothesis is required. -/
lemma coefficient (c F r Y b : Real) :
    (c/32)/(F*r)*Y*b = (c*b/(32*F*r))*Y := by ring

end ModuliLowCertificates1539
