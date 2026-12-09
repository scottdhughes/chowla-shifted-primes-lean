import BandProductDraft1030

namespace BandPort1030.Algebra

theorem exponent_identity (r b eps d A u K rho : Real) :
    -r * (b-eps) * (d*u/A-rho-K) =
      r*(b-eps)*(K+rho) + (-r*d*b/A+r*eps*d/A)*u := by
  ring

theorem exponent_bound (r b eps d A u K rho N : Real)
    (hr : 0 <= r) (hh : 0 <= b-eps) (hN : d*u/A-rho <= N) :
    -r*(b-eps)*(N-K) <=
      r*(b-eps)*(K+rho) + (-r*d*b/A+r*eps*d/A)*u := by
  have hm : -r*(b-eps) <= 0 := by nlinarith [mul_nonneg hr hh]
  calc
    _ <= -r*(b-eps)*(d*u/A-rho-K) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right hN K) hm
    _ = _ := exponent_identity r b eps d A u K rho

end BandPort1030.Algebra
