import MobPlan

namespace Opus1032

/-- Step-0 parameters for thm:chowla (fixed statement; proof to be supplied). -/
theorem params (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    ∃ c κ θ θ' β ε : ℝ, 2 ≤ c ∧ 0 < κ ∧ 0 < θ ∧ θ < θ' ∧ 2 * θ' + 3 * κ < 1 ∧ β < 1 - κ ∧
      κ < θ ∧ θ < 1 ∧ 0 < ε ∧ 1 - η ≤ β ∧ θ ≤ β ∧ ε - 2 ≤ -(1 - η) ∧
      2 * ε - 2 * MobPlan.gam0 c κ θ ≤ -(1 - η) := by
  have hL8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  obtain ⟨ℓ, hℓη⟩ : ∃ ℓ : ℝ, ℓ * η = 12 * Real.log 8 := ⟨_, div_mul_cancel₀ _ h0.ne'⟩
  have hℓpos : 0 < ℓ := by nlinarith
  have hℓge : Real.log 8 ≤ ℓ := by nlinarith [mul_pos hL8 (sub_pos.mpr h1)]
  refine ⟨Real.exp ℓ, η / 24, 1 / 2 - η / 4, 1 / 2 - 3 * η / 16, max (1 / 2 - η / 4) (1 - η),
    η / 24, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h8 : Real.exp (Real.log 8) ≤ Real.exp ℓ := Real.exp_le_exp.mpr hℓge
    rw [Real.exp_log (by norm_num)] at h8
    linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [max_lt_iff]; constructor <;> linarith
  · linarith
  · linarith
  · linarith
  · exact le_max_right _ _
  · exact le_max_left _ _
  · linarith
  · have hden : 0 < Real.log 8 + ℓ := by linarith
    have key : MobPlan.gam0 (Real.exp ℓ) (η / 24) (1 / 2 - η / 4)
        = (12 - 7 * η) / (2 * (12 + η)) := by
      unfold MobPlan.gam0
      rw [Real.log_mul (by norm_num) (Real.exp_pos ℓ).ne', Real.log_exp]
      rw [div_eq_div_iff hden.ne' (by linarith)]
      linear_combination ((12 - 7 * η) / 12) * hℓη
    rw [key]
    have h12 : 0 < 2 * (12 + η) := by linarith
    have hq : (1 - 11 * η / 12) / 2 ≤ (12 - 7 * η) / (2 * (12 + η)) := by
      rw [le_div_iff₀ h12]; nlinarith [sq_nonneg η]
    linarith

end Opus1032
