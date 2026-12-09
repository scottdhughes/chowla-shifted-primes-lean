import WCramPlan

/-! Draft: `WCPlan.DivSharp` from `WPlan.DensityDC`, `WPlan.ExpDC`, `WPlan.DCFacts`
(the Cramer form of `WDivSharp1234.divSharp` of WMob). Gate shape: `pg lean <WCPlan.DivSharp>
--uses <WPlan.DensityDC> --uses <WPlan.ExpDC> --uses <WPlan.DCFacts> --file WCDivSharp1272.lean
--module WCDivSharp1272 --decl WCDivSharp1272.divSharp`. -/

namespace WCDivSharp1272

open Finset

/-- (7): `Weighted.WCramBody` at `F = d_C`, `δ = C`, `E0 = 2DC` (`WPlan.DensityDC`), with
`exp(∑_{q≤x} d_C(q)/q) ≤ e^{CD'} L^C` (`WPlan.ExpDC`); the `B0` of `WCramBody` at `C`. -/
theorem divSharp (hD : WPlan.DensityDC) (hE : WPlan.ExpDC) (hF : WPlan.DCFacts) : WCPlan.DivSharp := by
  intro hW C hC
  obtain ⟨D, hD0, hDen⟩ := hD
  obtain ⟨D', hExp⟩ := hE
  obtain ⟨B0, hB0⟩ := hW C hC
  refine ⟨B0, ?_⟩
  intro η fa ν hη hηh hfa hν
  have hE0 : 0 ≤ 2 * D * (C : ℝ) := by positivity
  obtain ⟨K, x0, hK⟩ := hB0 (2 * D * C) η fa ν hE0 hη hηh hfa hν
  refine ⟨max K 0 * Real.exp ((C : ℝ) * D'), max x0 2, ?_⟩
  intro x hx f w hf hfb hw1 hw2
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have h := hK x hx0 (fun n => (TypeI.tau C n : ℝ)) (C : ℝ) f w (hF.2.2.2.2.2 C)
    (fun n _ => le_refl _) (Nat.cast_nonneg C) (le_refl _) (hDen C x hC) hf hfb hw1 hw2
  have hex := hExp C x hx2
  have hrp : 0 ≤ Real.log x ^ (-1 - (C : ℝ) / 2 + η) := Real.rpow_nonneg hLpos.le _
  have h1 : K * x * Real.log x ^ (-1 - (C : ℝ) / 2 + η) ≤
      max K 0 * x * Real.log x ^ (-1 - (C : ℝ) / 2 + η) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le) hrp
  have hsplit : Real.log x ^ (-1 - (C : ℝ) / 2 + η) * Real.log x ^ (C : ℝ) =
      Real.log x ^ ((C : ℝ) / 2 - 1 + η) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  calc _ ≤ K * x * Real.log x ^ (-1 - (C : ℝ) / 2 + η) *
        Real.exp (∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (TypeI.tau C q : ℝ) / (q : ℝ)) := h
    _ ≤ max K 0 * x * Real.log x ^ (-1 - (C : ℝ) / 2 + η) *
        (Real.exp ((C : ℝ) * D') * Real.log x ^ (C : ℝ)) :=
        mul_le_mul h1 hex (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (le_max_right _ _) hxpos.le) hrp)
    _ = max K 0 * Real.exp ((C : ℝ) * D') * x *
        (Real.log x ^ (-1 - (C : ℝ) / 2 + η) * Real.log x ^ (C : ℝ)) := by ring
    _ = max K 0 * Real.exp ((C : ℝ) * D') * x * Real.log x ^ ((C : ℝ) / 2 - 1 + η) := by
        rw [hsplit]

end WCDivSharp1272
