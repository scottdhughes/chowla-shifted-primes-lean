import SqTwistPlan

namespace Sol1392

/-- The exact slack is H*K + T*B. Generated from a symbolic certificate. -/
theorem coefficient_bound (H T K B : Real)
    (hH : 0 <= H) (hT : 0 <= T) (hK : 0 <= K) (hB : 0 <= B) :
    H*B + T*K <= (H+T)*(K+B) := by
  have identity : (H+T)*(K+B) - (H*B+T*K) = H*K+T*B := by ring
  have slack : 0 <= H*K+T*B := add_nonneg (mul_nonneg hH hK) (mul_nonneg hT hB)
  linarith

end Sol1392
