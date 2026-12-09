import MobPlan

namespace MobRootLocal1029

lemma parameters (η : ℝ) (hη : 0 < η) (hηh : η < 1 / 2) :
    ∃ c κ θ θ' ε : ℝ,
      2 ≤ c ∧ 0 < κ ∧ 0 < θ ∧ κ < θ ∧ θ < θ' ∧ θ < 1 ∧
      2 * θ' + 3 * κ < 1 ∧ 1 - η < 1 - κ ∧ 0 < ε ∧
      -2 + ε ≤ -(1 / 2 : ℝ) + η ∧ -1 + ε ≤ -(1 / 2 : ℝ) + η ∧
      -MobPlan.gam0 c κ θ + 2 * ε ≤ -(1 / 2 : ℝ) + η := by
  let κ := η / 24
  let θ := 1 / 2 - η / 4
  let θ' := 1 / 2 - 3 * η / 16
  let ε := η / 16
  let m := 8 / η
  let c := (8 : ℝ) ^ m
  have hm : 1 ≤ m := by dsimp [m]; rw [le_div_iff₀ hη]; linarith
  have hc8 : 8 ≤ c := by
    simpa [c] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hm
  have hc : 0 < c := by linarith
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlogc : Real.log c = m * Real.log 8 := by
    exact Real.log_rpow (by norm_num) m
  have hlog8c : Real.log (8 * c) = (1 + m) * Real.log 8 := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hc), hlogc]
    ring
  have hgamma : MobPlan.gam0 c κ θ = (1 / 2 - 7 * η / 24) * 8 / (8 + η) := by
    unfold MobPlan.gam0
    rw [hlogc, hlog8c]
    dsimp [θ, κ, m]
    field_simp
    <;> ring
  have hmargin : (-(1 / 2 : ℝ) + η) - (-MobPlan.gam0 c κ θ + 2 * ε) ≥ 0 := by
    rw [hgamma]
    have hd : 0 < 8 + η := by linarith
    have hcert :
        ((-(1 / 2 : ℝ) + η) - (-((1 / 2 - 7 * η / 24) * 8 / (8 + η)) + 2 * ε)) *
          (8 + η) = 25 * η / 6 + 7 * η ^ 2 / 8 := by
      dsimp [ε]
      field_simp
      <;> ring
    have hp : 0 ≤ 25 * η / 6 + 7 * η ^ 2 / 8 := by positivity
    nlinarith
  refine ⟨c, κ, θ, θ', ε, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [κ, θ, θ', ε] at * <;> linarith

end MobRootLocal1029