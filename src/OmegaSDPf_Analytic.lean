import OmegaSDPlan

/-!
# `OmegaSDPlan.Analytic` from `OmegaSDPlan.F1Analytic` and `OmegaSDPlan.CauchyEst`

Given `0 < R < R1 < 3`:
* `F1Analytic` at `R1` gives `M` with `z ↦ F1(b_{w,z})` differentiable on `ball 0 R1` and
 `‖F1(b_{w,z})‖ ≤ M` on `‖z‖ ≤ R1`, for every `w ≥ 3`; `M ≥ 0` (its bound at `w = 3`, `z = 0`).
* `z ↦ Γ(1+z)⁻¹` is entire (`Complex.differentiable_one_div_Gamma` composed with `z ↦ 1 + z`), hence
 bounded on the compact `closedBall 0 R1` by some `K` (`IsCompact.exists_bound_of_continuousOn`).
* `Gfun w = F1(b_{w,·}) · Γ(1+·)⁻¹` is differentiable on `ball 0 R1` and `‖Gfun w‖ ≤ S0 := M K` on
 `‖z‖ ≤ R1`, hence on `ball 0 R1` and on `‖z‖ ≤ R`.
* `CauchyEst` with `R2 = R`, `R1`, `S0` gives `‖G'‖ ≤ S1 := 2 S0/(R1 - R)` and
 `‖G''‖ ≤ S2 := 16 S0/(R1 - R)²` on `‖z‖ ≤ R`.
The constants `S0, S1, S2` are chosen from `R, R1` only (through `M` and `K`), before `w`.
Gate: `pg lean <Analytic node> --uses <F1Analytic node> --uses <CauchyEst node>
--file OmegaSDPf_Analytic.lean --module OmegaSDPf_Analytic --decl OmegaSDPf_Analytic.main`.
-/

namespace OmegaSDPf_Analytic

open OmegaSD OmegaSDPlan

/-- `z ↦ Γ(1+z)⁻¹` is entire. -/
theorem differentiable_inv_Gamma_one_add :
    Differentiable ℂ (fun z : ℂ => (Complex.Gamma (1 + z))⁻¹) :=
  Complex.differentiable_one_div_Gamma.comp ((differentiable_const (1 : ℂ)).add differentiable_id)

theorem main (hF : F1Analytic) (hC : CauchyEst) : Analytic := by
  intro R R1 hR hRR1 hR13
  have hR1 : 0 < R1 := lt_trans hR hRR1
  obtain ⟨M, hM⟩ := hF R1 hR1 hR13
  have hz0 : ‖(0 : ℂ)‖ ≤ R1 := by simp [hR1.le]
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) ((hM 3 le_rfl).2 0 hz0)
  -- `Γ(1+z)⁻¹` is bounded on the closed disc of radius `R1`
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) R1).exists_bound_of_continuousOn
    differentiable_inv_Gamma_one_add.continuous.continuousOn
  refine ⟨M * K, 2 * (M * K) / (R1 - R), 16 * (M * K) / (R1 - R) ^ 2, fun w hw => ?_⟩
  obtain ⟨hdiff, hbd⟩ := hM w hw
  have hGdiff : DifferentiableOn ℂ (Gfun w) (Metric.ball 0 R1) := by
    have h := hdiff.mul differentiable_inv_Gamma_one_add.differentiableOn
    exact h
  have hGbd : ∀ ζ : ℂ, ‖ζ‖ ≤ R1 → ‖Gfun w ζ‖ ≤ M * K := by
    intro ζ hζ
    rw [Gfun, norm_mul]
    exact mul_le_mul (hbd ζ hζ) (hK ζ (mem_closedBall_zero_iff.mpr hζ)) (norm_nonneg _) hM0
  refine ⟨hGdiff, fun ζ hζ => ⟨hGbd ζ (le_trans hζ hRR1.le), ?_⟩⟩
  exact hC R R1 (M * K) hR.le hRR1 (Gfun w) hGdiff
    (fun ξ hξ => hGbd ξ (le_of_lt (mem_ball_zero_iff.mp hξ))) ζ hζ

end OmegaSDPf_Analytic
