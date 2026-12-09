import OmegaSDPlan

/-!
# `OmegaSDPlan.CauchyEst` (classical, standalone)

Cauchy's estimates for `G'` and `G''` on the closed disc `‖ζ‖ ≤ R2` from a bound `‖G‖ ≤ S0` on the
open disc `‖ζ‖ < R1`, `0 ≤ R2 < R1`, with `δ = R1 - R2`:
* `‖G'(ζ)‖ ≤ S0 / (δ/2)`, from the circle of radius `δ/2` about `ζ` (inside the open disc);
* `‖G'(x)‖ ≤ S0 / (δ/4)` on the circle `‖x - ζ‖ = δ/4`, from the circle of radius `δ/4` about `x`;
* `‖G''(ζ)‖ ≤ (S0/(δ/4)) / (δ/4)`, from the circle of radius `δ/4` about `ζ`, applied to `G'`
 (complex differentiable on the open disc: `DifferentiableOn.deriv`).
Gate: `pg lean <CauchyEst node> --file OmegaSDPf_CauchyEst.lean --module OmegaSDPf_CauchyEst
--decl OmegaSDPf_CauchyEst.main`.
-/

namespace OmegaSDPf_CauchyEst

open Metric

/-- Cauchy's estimate for the first derivative, for a function differentiable on a set containing
the closed disc. -/
theorem deriv_bound {G : ℂ → ℂ} {U : Set ℂ} (hG : DifferentiableOn ℂ G U) {ξ : ℂ} {r S : ℝ}
    (hr : 0 < r) (hsub : closedBall ξ r ⊆ U) (hS : ∀ x ∈ sphere ξ r, ‖G x‖ ≤ S) :
    ‖deriv G ξ‖ ≤ S / r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr _ hS
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball ξ hr.ne']
  exact hG.mono hsub

/-- A closed disc `closedBall ξ r` with `‖ξ‖ + r < R1` lies in the open disc `ball 0 R1`. -/
theorem closedBall_sub {ξ : ℂ} {r R1 : ℝ} (h : ‖ξ‖ + r < R1) : closedBall ξ r ⊆ ball 0 R1 := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm] at hx
  rw [mem_ball, dist_zero_right]
  calc ‖x‖ = ‖(x - ξ) + ξ‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - ξ‖ + ‖ξ‖ := norm_add_le _ _
    _ < R1 := by linarith

/-- A point on the circle `sphere ζ r` has norm at most `‖ζ‖ + r`. -/
theorem norm_le_of_mem_sphere {ζ x : ℂ} {r : ℝ} (hx : x ∈ sphere ζ r) : ‖x‖ ≤ ‖ζ‖ + r := by
  rw [mem_sphere, dist_eq_norm] at hx
  calc ‖x‖ = ‖(x - ζ) + ζ‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - ζ‖ + ‖ζ‖ := norm_add_le _ _
    _ = ‖ζ‖ + r := by rw [hx]; ring

theorem main : OmegaSDPlan.CauchyEst := by
  intro R2 R1 S0 hR2 hR12 G hG hS ζ hζ
  have hδ : 0 < R1 - R2 := by linarith
  have hball : IsOpen (ball (0 : ℂ) R1) := isOpen_ball
  -- the bound `‖G‖ ≤ S0` on any circle about `ξ` of radius `r` with `‖ξ‖ + r < R1`
  have hcirc : ∀ (ξ : ℂ) (r : ℝ), ‖ξ‖ + r < R1 → ∀ x ∈ sphere ξ r, ‖G x‖ ≤ S0 :=
    fun ξ r h x hx => hS x (closedBall_sub h (sphere_subset_closedBall hx))
  -- first derivative: the circle of radius `δ/2` about `ζ`
  have h1 : ‖deriv G ζ‖ ≤ S0 / ((R1 - R2) / 2) := by
    have hlt : ‖ζ‖ + (R1 - R2) / 2 < R1 := by linarith
    exact deriv_bound hG (by linarith) (closedBall_sub hlt) (hcirc ζ _ hlt)
  -- `deriv G` is complex differentiable on the open disc
  have hG' : DifferentiableOn ℂ (deriv G) (ball 0 R1) := hG.deriv hball
  -- `‖G'‖ ≤ S0/(δ/4)` on the circle of radius `δ/4` about `ζ`
  have h2 : ∀ x ∈ sphere ζ ((R1 - R2) / 4), ‖deriv G x‖ ≤ S0 / ((R1 - R2) / 4) := by
    intro x hx
    have hx' := norm_le_of_mem_sphere hx
    have hlt : ‖x‖ + (R1 - R2) / 4 < R1 := by linarith
    exact deriv_bound hG (by linarith) (closedBall_sub hlt) (hcirc x _ hlt)
  -- second derivative: the circle of radius `δ/4` about `ζ`, applied to `G'`
  have h3 : ‖deriv (deriv G) ζ‖ ≤ (S0 / ((R1 - R2) / 4)) / ((R1 - R2) / 4) := by
    have hlt : ‖ζ‖ + (R1 - R2) / 4 < R1 := by linarith
    exact deriv_bound hG' (by linarith) (closedBall_sub hlt) h2
  have hne : R1 - R2 ≠ 0 := hδ.ne'
  constructor
  · calc ‖deriv G ζ‖ ≤ S0 / ((R1 - R2) / 2) := h1
      _ = 2 * S0 / (R1 - R2) := by field_simp
  · calc ‖deriv (deriv G) ζ‖ ≤ (S0 / ((R1 - R2) / 4)) / ((R1 - R2) / 4) := h3
      _ = 16 * S0 / (R1 - R2) ^ 2 := by field_simp; ring

end OmegaSDPf_CauchyEst
