import DkPlan

/-!
# Root of DkModel: `DkModel.MainDkModel` from the plan statements `Sieve`, `Large`, `NonPrinc`, `Tail`,
`EvalI`, `Collect` (in this order). (S7) is the seam `Collect`; the root is the triangle inequality.
-/

open Finset

namespace DkRoot

theorem cZ_nonneg (w : ℝ) : 0 ≤ DkModel.cZ w := by
  unfold DkModel.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem tri (M SS SA SB Qx : ℂ) (c E6 E1 E2 E3 : ℝ) (hc : 0 ≤ c) (b6 : ‖M - Qx‖ ≤ E6)
    (b2 : ‖SS‖ ≤ E2) (b1 : ‖SA‖ ≤ E1) (b3 : ‖SB‖ ≤ E3) :
    ‖M + (c : ℂ) * (SS + SA - SB) - Qx‖ ≤ E6 + c * (E2 + E1 + E3) := by
  have key : M + (c : ℂ) * (SS + SA - SB) - Qx = (M - Qx) + (c : ℂ) * (SS + SA - SB) := by ring
  rw [key]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  refine add_le_add b6 (mul_le_mul_of_nonneg_left ?_ hc)
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
  exact add_le_add (add_le_add b2 b1) b3

theorem root (hSieve : DkPlan.Sieve) (hLarge : DkPlan.Large) (hNP : DkPlan.NonPrinc)
    (hTail : DkPlan.Tail) (hEval : DkPlan.EvalI) (hCol : DkPlan.Collect) :
    DkModel.MainDkModel := by
  intro hTw hTa hRe hMo hCZ k h hk hh
  obtain ⟨C1, x1, h1⟩ := hLarge hRe hMo k h hk hh
  obtain ⟨C2, x2, h2⟩ := hNP k h hk hh
  obtain ⟨C3, x3, h3⟩ := hTail hRe hMo k h hk hh
  obtain ⟨C6, x6, h6⟩ := hEval hTw hTa k h hk hh
  obtain ⟨K, x7, h7⟩ := hCol hCZ k hk C1 C2 C3 C6
  refine ⟨K, max (max (max x1 x2) (max x3 x6)) x7, ?_⟩
  intro x w hx hw2 hwh hwx
  have hx1 : x1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hx6 : x6 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hx7 : x7 ≤ x := le_trans (le_max_right _ _) hx
  rw [hSieve k h x w (DkPlan.E0 k x) hh hwh]
  exact le_trans (tri _ _ _ _ _ _ _ _ _ _ (cZ_nonneg w) (h6 x w hx6 hw2 hwh) (h2 x w hx2 hw2 hwh)
    (h1 x w hx1 hw2 hwh) (h3 x w hx3 hw2 hwh)) (h7 x w hx7 hw2 hwx)

end DkRoot
