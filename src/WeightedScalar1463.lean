import Mathlib
namespace WeightedScalar1463
theorem decompose (s v g h u c fy fx : Real) :
    s-c*fx = (s-v*(g-h))+v*(g-u*fy)-v*h+(v*u-c)*fy+c*(fy-fx) := by ring
end WeightedScalar1463
