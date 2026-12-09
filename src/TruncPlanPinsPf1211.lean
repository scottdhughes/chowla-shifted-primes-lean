import TruncPlan

/-! Draft proof of the pin `TruncPlan.PlanPins` (n37). Fresh namespace. -/

namespace TruncPlanPinsPf1211

open TruncPlan

theorem planPins : TruncPlan.PlanPins := by
  refine ⟨fun V γ => ⟨by simp [gLow], by simp [gHigh]⟩, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  · simp [gLow]
  · simp [gHigh]
  · simp [gLow]
  · simp [gHigh]
  · intro V γ h hh
    by_cases hc : ‖γ h‖ ≤ V
    · simp [gLow, gHigh, hh, hc, not_lt.mpr hc]
    · simp [gLow, gHigh, hh, hc, lt_of_not_ge hc]

end TruncPlanPinsPf1211
