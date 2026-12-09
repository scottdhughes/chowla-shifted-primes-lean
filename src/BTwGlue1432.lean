import SqModelPlan

/-! Gate proof of SqPlan.BTwistTransfer (n84), --uses n77 n79 n82: the three sub-lemmas (3a) `TwistConv`,
(3b) `ConvSplit`, (3c) `SmoothMoment` of the frozen plan file give (3) `BTwistTransfer`. -/

namespace BTwGlue1432

open Finset

theorem transfer_of (h3a : SqPlan.TwistConv) (h3b : SqPlan.ConvSplit) (h3c : SqPlan.SmoothMoment) :
    SqPlan.BTwistTransfer := by
  intro hB A hA θ Kb hθ hθ1 hKb ν hν
  obtain ⟨C1, hC1⟩ := h3b ν hν
  obtain ⟨C2, x2, hC2⟩ := h3c θ Kb hθ hKb
  obtain ⟨C, x1, hC⟩ := h3a hB A hA θ (|C1| * |C2| + |C2|) hθ hθ1
  refine ⟨C, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx BB hBB hsum D hD r ψ hr hψ u1 hu1 w Y hY
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  obtain ⟨c, hid, hmom⟩ := hC1 BB D hD r ψ hr u1 hu1 w
  rw [Finset.sum_congr rfl (fun h hh => hid h (Finset.mem_Icc.1 hh).1)]
  apply hC x hx1 r ψ hr hψ c Y hY
  have hLpos : 0 < Real.log x := lt_of_lt_of_le one_pos hL
  have hε0 : 0 ≤ Real.log x ^ (-θ) / 2 := by
    have := Real.rpow_pos_of_pos hLpos (-θ); linarith
  have hε1 : Real.log x ^ (-θ) / 2 ≤ 1 / 2 := by
    have : Real.log x ^ (-θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
    linarith
  have h1 := hmom (Real.log x ^ (-θ) / 2) Y hε0 hε1
  have h2 := hC2 x hx2 BB hBB hsum Y
  set S := ∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ∈ BB),
      (m.divisors.card : ℝ) * (m : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) with hSdef
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hC0 : C2 ≤ |C1| * |C2| + |C2| := by
    have := mul_nonneg (abs_nonneg C1) (abs_nonneg C2); have := le_abs_self C2; linarith
  have hLC : Real.log x ^ C2 ≤ Real.log x ^ (|C1| * |C2| + |C2|) :=
    Real.rpow_le_rpow_of_exponent_le hL hC0
  have hLC0 : 0 ≤ Real.log x ^ (|C1| * |C2| + |C2|) := Real.rpow_nonneg hLpos.le _
  have hLC2 : 0 ≤ Real.log x ^ C2 := Real.rpow_nonneg hLpos.le _
  calc ∑ d ∈ Icc 1 ⌊Y⌋₊, ‖c d‖ * (d : ℝ) ^ (Real.log x ^ (-θ) / 2 - 1) ≤ C1 * S := h1
    _ ≤ |C1| * S := mul_le_mul_of_nonneg_right (le_abs_self _) hS0
    _ ≤ |C1| * (C2 * Real.log x ^ C2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ ≤ |C1| * (|C2| * Real.log x ^ (|C1| * |C2| + |C2|)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc C2 * Real.log x ^ C2 ≤ |C2| * Real.log x ^ C2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hLC2
          _ ≤ |C2| * Real.log x ^ (|C1| * |C2| + |C2|) :=
              mul_le_mul_of_nonneg_left hLC (abs_nonneg _)
    _ ≤ (|C1| * |C2| + |C2|) * Real.log x ^ (|C1| * |C2| + |C2|) := by
        have := mul_nonneg (abs_nonneg C2) hLC0
        nlinarith [abs_nonneg C1, abs_nonneg C2]

end BTwGlue1432
