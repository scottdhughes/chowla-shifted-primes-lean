import OmModelPlan

/-! Local Lean prework: a proof of the DRAFT statement `OmPlan.OmTwistTransfer`, step (C3) of
node n27 (plan file OmModelPlan.lean, sha256 12bf376c...), from the DRAFT statements (C3a) `OmPlan.OmTwistConv`,
(C3b) `OmPlan.OmConvSplit` and the reused (C3c) `SqPlan.SmoothMoment`, taken as hypotheses in this order (for a
later `pg lean --uses`). NOT a gate submission: the statements are not frozen.

Adapted from BTwGlue1432 (pack sqmodel). Order of the constants: `C1` of (C3b) (absolute: no `ν` here), then
`(C2, x2)` of (C3c) at `(θ, Kb)`, then `(C, x1)` of (C3a) at `(A, θ, C0)` with `C0 = |C1| |C2| + |C2|`;
`x0 = max (max x1 x2) e`. For `x ≥ x0` and the data `BB, D, r, ψ, u1, z, w`, (C3b) gives `c` with `g = c ⋆ z^Ω ψ`
on `h ≥ 1`, and the moment of `c` at `ε = L^{−θ}/2 ∈ [0, 1/2]` is `≤ C1 · (C3c) ≤ C0 L^{C0}`; then (C3a). -/

namespace OmTwGlue1604

open Finset

theorem transfer_of (h3a : OmPlan.OmTwistConv) (h3b : OmPlan.OmConvSplit) (h3c : SqPlan.SmoothMoment) :
    OmPlan.OmTwistTransfer := by
  intro hOm A hA θ Kb hθ hθ1 hKb
  obtain ⟨C1, hC1⟩ := h3b
  obtain ⟨C2, x2, hC2⟩ := h3c θ Kb hθ hKb
  obtain ⟨C, x1, hC⟩ := h3a hOm A hA θ (|C1| * |C2| + |C2|) hθ hθ1
  refine ⟨C, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx BB hBB hsum D hD r ψ hr hψ u1 hu1 z hz w Y hY
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL
  obtain ⟨c, hid, hmom⟩ := hC1 BB D hD r ψ hr u1 hu1 w z hz
  rw [sum_congr rfl (fun h hh => hid h (mem_Icc.1 hh).1)]
  refine hC x hx1 r ψ hr hψ z hz c Y hY ?_
  have hε0 : 0 ≤ Real.log x ^ (-θ) / 2 := by
    have := Real.rpow_pos_of_pos hLpos (-θ); linarith
  have hε1 : Real.log x ^ (-θ) / 2 ≤ 1 / 2 := by
    have : Real.log x ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
    linarith
  set S := ∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
      (m.divisors.card : ℝ) * (m : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) with hSdef
  have h1 : ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) ≤ C1 * S :=
    hmom (Real.log x ^ (-θ) / 2) Y hε0 hε1
  have h2 : S ≤ C2 * Real.log x ^ C2 := hC2 x hx2 BB hBB hsum Y
  have hS0 : 0 ≤ S :=
    sum_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  set C0 := |C1| * |C2| + |C2| with hC0
  have hC20 : C2 ≤ C0 := by
    have := mul_nonneg (abs_nonneg C1) (abs_nonneg C2); have := le_abs_self C2; linarith
  have hLC : Real.log x ^ C2 ≤ Real.log x ^ C0 := Real.rpow_le_rpow_of_exponent_le hL hC20
  have hLC0 : 0 ≤ Real.log x ^ C0 := Real.rpow_nonneg hLpos.le _
  have hLC2 : 0 ≤ Real.log x ^ C2 := Real.rpow_nonneg hLpos.le _
  calc ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) ≤ C1 * S := h1
    _ ≤ |C1| * S := mul_le_mul_of_nonneg_right (le_abs_self _) hS0
    _ ≤ |C1| * (|C2| * Real.log x ^ C0) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc S ≤ C2 * Real.log x ^ C2 := h2
          _ ≤ |C2| * Real.log x ^ C2 := mul_le_mul_of_nonneg_right (le_abs_self _) hLC2
          _ ≤ |C2| * Real.log x ^ C0 := mul_le_mul_of_nonneg_left hLC (abs_nonneg _)
    _ ≤ C0 * Real.log x ^ C0 := by
        have := mul_nonneg (abs_nonneg C2) hLC0
        rw [hC0]; nlinarith [abs_nonneg C1, abs_nonneg C2]

end OmTwGlue1604
