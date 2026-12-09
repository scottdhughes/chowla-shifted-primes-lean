import TitchPlan

/-!
# `TitchPlan.CoeffId` from `TitchPlan.MellinBound` (n19) and `TitchPlan.LaurentMatch` (n20)

The bound of `MellinBound` is exactly the premise of `LaurentMatch`, at the same `k` and `c`.
-/

namespace TitchCoeffId1327

/-- `TitchPlan.CoeffId`, assuming `TitchPlan.MellinBound` and `TitchPlan.LaurentMatch` (in this order). -/
theorem coeffId_of (hM : TitchPlan.MellinBound) (hL : TitchPlan.LaurentMatch) : TitchPlan.CoeffId := by
  intro k c K hk hP
  exact hL k c hk (hM k c K hk hP)

end TitchCoeffId1327
