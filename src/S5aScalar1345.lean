import Mathlib

namespace S5aPf1345

/-- Certificate: the expanded difference is the zero polynomial. -/
theorem scalar_sub (a b x : Complex) :
    a * (x - b * x) = x * (a * (1 - b)) := by
  ring

end S5aPf1345
