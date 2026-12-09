import WeightedPlan

/-! Proof of `WPlan.DivSharp` (graph n99) from `WPlan.DensityDC` (n93), `WPlan.ExpDC` (n96) and `WPlan.DCFacts`
(n77). Gate: `pg lean n99 --uses n93 --uses n96 --uses n77 --file WDivSharp1234.lean
--module WDivSharp1234 --decl WDivSharp1234.divSharp`. -/

namespace WDivSharp1234

open Finset

/-- (10): `Weighted.WMobBody` at `F = d_C`, `δ = C`, `E0 = 2DC` and `exp(∑ d_C(q)/q) ≤ e^{CD'} L^C`. -/
theorem divSharp (hD : WPlan.DensityDC) (hE : WPlan.ExpDC) (hF : WPlan.DCFacts) : WPlan.DivSharp := by
  intro hW C η a1 a2 b1 b2 hC hη hηh ha1 ha2 hne
  obtain ⟨D, hD0, hDen⟩ := hD
  obtain ⟨D', hExp⟩ := hE
  have hE0 : 0 ≤ 2 * D * (C : ℝ) := by positivity
  obtain ⟨K, x0, hK⟩ := hW C (2 * D * C) η a1 a2 b1 b2 hC hE0 hη hηh ha1 ha2 hne
  refine ⟨max K 0 * Real.exp ((C : ℝ) * D'), max x0 2, ?_⟩
  intro x hx f g hf hfb hg hgp
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have h := hK x hx0 (fun n => (TypeI.tau C n : ℝ)) (C : ℝ) f g (hF.2.2.2.2.2 C)
    (fun n _ => le_refl _) (Nat.cast_nonneg C) (le_refl _) (hDen C x hC) hf hfb hg hgp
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

end WDivSharp1234
