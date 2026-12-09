import WCramPlan

/-! Draft: `Weighted.MainDCram` from `WCPlan.DivSharp` (step (7); the Cramer form of
`WMainD1234.rootD` of WMob). Gate shape: `pg lean <MainDCram> --uses <WCPlan.DivSharp>
--file WCRootD1272.lean --module WCRootD1272 --decl WCRootD1272.rootD`. -/

namespace WCRootD1272

open Finset

/-- The root of `Weighted.MainDCram`: `C/2 − 1 + η ≤ C(1/2 + η) − 1` (as `C ≥ 1`) and `L ≥ 1` for `x ≥ e`;
the same `B0`. -/
theorem rootD (hS : WCPlan.DivSharp) : Weighted.MainDCram := by
  intro hW C hC
  obtain ⟨B0, hB0⟩ := hS hW C hC
  refine ⟨B0, ?_⟩
  intro η fa ν hη hηh hfa hν
  obtain ⟨K, x0, hK⟩ := hB0 η fa ν hη hηh hfa hν
  refine ⟨max K 0, max x0 (Real.exp 1), ?_⟩
  intro x hx f w hf hfb hw1 hw2
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have h := hK x hx0 f w hf hfb hw1 hw2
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

end WCRootD1272
