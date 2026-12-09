import OmFinalPlan

namespace OmFinalArithmetic1635

theorem exponent_bound (r d g q t : Real) (hr0 : 0 <= r) (hr : r <= 3/2)
    (hd : 0 <= d) (hg : 1/2 - d/4 <= g)
    (he : r/2 - 1 - t + q <= -(3*d)) :
    r*(1-g) - 1 - t + (1+r)*d/8 <= -q - 2*d := by
  have hc : -q - 2*d - (r*(1-g) - 1 - t + (1+r)*d/8) =
      (-3*d - (r/2 - 1 - t + q)) + r*(g-(1/2-d/4)) +
        (3/2-r)*(3*d/8) + 5*d/16 := by ring
  have h1 := mul_nonneg hr0 (sub_nonneg.mpr hg)
  have h2 := mul_nonneg (sub_nonneg.mpr hr) (show 0 <= 3*d/8 by positivity)
  linarith

end OmFinalArithmetic1635
