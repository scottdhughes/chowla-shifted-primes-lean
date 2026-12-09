import TitchTailAnalytic1330

namespace TitchDerivBound1330
open Finset Titch TitchTailAnalytic1330 Metric

theorem derivBound_of (hdisc : TitchPlan.DiscBound) : TitchPlan.DerivBound := by
  intro k h hk hh
  obtain ⟨W0, C, H⟩ := hdisc k h hk hh
  refine ⟨max W0 (Real.exp 2), C, ?_⟩
  intro w n hw
  have hwW : W0 ≤ w := (le_max_left _ _).trans hw
  have hwe : Real.exp 2 ≤ w := (le_max_right _ _).trans hw
  have hw0 : 0 < w := (Real.exp_pos 2).trans_le hwe
  have hlog : 2 ≤ Real.log w := (Real.le_log_iff_exp_le hw0).2 hwe
  have hlog0 : 0 < Real.log w := by linarith
  have hr : 0 < 1 / Real.log w := by positivity
  have hrhalf : 1 / Real.log w ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hlog0).2
    linarith
  have hd : DifferentiableOn ℂ (fun s => Aw k h w s - A k h s)
      {s : ℂ | (1 / 4 : ℝ) < s.re} :=
    (aw_differentiable k h w).differentiableOn.sub
      (OwnerTitch.A_differentiableOn k h hh (1 / 4) (by norm_num))
  have hball : closedBall (1 : ℂ) (1 / Real.log w) ⊆
      {s : ℂ | (1 / 4 : ℝ) < s.re} := by
    intro s hs
    have hs' : ‖s - 1‖ ≤ 1 / Real.log w := mem_closedBall_iff_norm.mp hs
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (s-1)).trans (hs'.trans hrhalf))).1
    simp only [Complex.sub_re, Complex.one_re] at hre
    change (1 / 4 : ℝ) < s.re
    linarith
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hd.diffContOnCl_ball hball) (fun s hs => H w s hwW (le_of_eq (mem_sphere_iff_norm.mp hs)))
  calc
    ‖iteratedDeriv n (fun s => Aw k h w s - A k h s) 1‖
      ≤ (n.factorial : ℝ) * (C / w) / (1 / Real.log w) ^ n := hc
    _ = (n.factorial : ℝ) * C * Real.log w ^ n / w := by
      simp only [one_div, inv_pow, div_inv_eq_mul]
      ring

end TitchDerivBound1330
