import CramerPlan

/-!
# Local proof (NOT submitted): `CramerPlan.Params`.
`θ = 1/2 - η/4`, `θ' = 1/2 - η/8`, `κ = η/24`, `c = 8^m` with `m > (1/2 - η)/(17η/24)`, so that
`γ_0 = (θ - κ) m/(m+1) > 1/2 - η`.
-/

namespace CramerParamsLocal

theorem params : CramerPlan.Params := by
  intro η hη0 hη1
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 2 - η) / (17 * η / 24))
  have hm0 : (0 : ℝ) ≤ (1 / 2 - η) / (17 * η / 24) := by
    apply div_nonneg <;> linarith
  have hmpos : (0 : ℝ) < m := lt_of_le_of_lt hm0 hm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hmpos; simp at hmpos
    · exact h
  refine ⟨1 / 2 - η / 4, 1 / 2 - η / 8, η / 24, (8 : ℝ) ^ m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (2 : ℝ) ≤ 8 := by norm_num
      _ = (8 : ℝ) ^ 1 := by norm_num
      _ ≤ (8 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
  · linarith
  · linarith
  · linarith
  · linarith
  · -- γ0 = (θ - κ) * log (8^m) / log (8 * 8^m) = (θ - κ) * m / (m + 1)
    unfold MobPlan.gam0
    have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
    have h1 : Real.log ((8 : ℝ) ^ m) = m * Real.log 8 := Real.log_pow 8 m
    have h2 : Real.log (8 * (8 : ℝ) ^ m) = (m + 1) * Real.log 8 := by
      rw [← pow_succ', Real.log_pow]; push_cast; ring
    rw [h1, h2]
    have hm' : (1 / 2 - η) < m * (17 * η / 24) := by
      have h17 : 0 < 17 * η / 24 := by linarith
      have := (div_lt_iff₀ h17).mp hm
      linarith
    have hden : 0 < ((m : ℝ) + 1) * Real.log 8 := by positivity
    rw [lt_div_iff₀ hden]
    nlinarith [hl8, hmpos]

end CramerParamsLocal
