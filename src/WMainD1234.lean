import WeightedPlan

/-! Proof of `Weighted.MainDMob` (graph n59) from `WPlan.DivSharp` (n99). Gate:
`pg lean n59 --uses n99 --file WeightedPlan.lean --file MobPlanDefs.lean --file AmpDefs.lean
--file WMainD1234.lean --module WMainD1234 --decl WMainD1234.rootD`. -/

namespace WMainD1234

open Finset

/-- `Weighted.MainDMob` from the sharper exponent `C/2 - 1 + η`: `C/2 - 1 + η ≤ C(1/2 + η) - 1` as `C ≥ 1`,
and `L ≥ 1` for `x ≥ e`. -/
theorem rootD (hS : WPlan.DivSharp) : Weighted.MainDMob := by
  intro hW C η a1 a2 b1 b2 hC hη hηh ha1 ha2 hne
  obtain ⟨K, x0, hK⟩ := hS hW C η a1 a2 b1 b2 hC hη hηh ha1 ha2 hne
  refine ⟨max K 0, max x0 (Real.exp 1), ?_⟩
  intro x hx f g hf hfb hg hgp
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have h := hK x hx0 f g hf hfb hg hgp
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hexp : (C : ℝ) / 2 - 1 + η ≤ (C : ℝ) * (1 / 2 + η) - 1 := by nlinarith
  have hpow : Real.log x ^ ((C : ℝ) / 2 - 1 + η) ≤ Real.log x ^ ((C : ℝ) * (1 / 2 + η) - 1) :=
    Real.rpow_le_rpow_of_exponent_le hL hexp
  have hrp : 0 ≤ Real.log x ^ ((C : ℝ) / 2 - 1 + η) := Real.rpow_nonneg (by linarith) _
  calc _ ≤ K * x * Real.log x ^ ((C : ℝ) / 2 - 1 + η) := h
    _ ≤ max K 0 * x * Real.log x ^ ((C : ℝ) / 2 - 1 + η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le) hrp
    _ ≤ max K 0 * x * Real.log x ^ ((C : ℝ) * (1 / 2 + η) - 1) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (le_max_right _ _) hxpos.le)

end WMainD1234
