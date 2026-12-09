import Mathlib
namespace OmegaSDExtractionCertificates
theorem error_scale (c x l e a y : Real) :
    (c*x/l^2)*(e*a*y) = (e*c*(x/l)*a)*(y/l) := by ring
theorem sum_scale (e c d h a k y : Real) :
    e*c*h*a*k/y^2 + e*d*h*a*k/y^2 = e*(d+c)*h*a*k/y^2 := by ring
end OmegaSDExtractionCertificates
