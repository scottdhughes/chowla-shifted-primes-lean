import TitchPlan

/-! Root draft: `Titch.MainTail` from (L5) `TitchPlan.CoeffBound` and (L7) `TitchPlan.SmallW`; (L6) is done here. -/

namespace TitchRootTail

open Finset Titch TitchPlan

/-- Root: (L5) and (L7) give `Titch.MainTail`. -/
theorem mainTail_of (h5 : TitchPlan.CoeffBound) (h7 : TitchPlan.SmallW) : Titch.MainTail := by
  intro k h hk hh
  obtain ⟨W0, C0, hC0⟩ := h5 k h hk hh
  obtain ⟨C1, hC1⟩ := h7 k h hk hh W0
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (max C0 C1) 0 := ⟨_, rfl⟩
  have hCnn : 0 ≤ C := by rw [hC]; exact le_max_right _ _
  have hC0C : C0 ≤ C := by rw [hC]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hC1C : C1 ≤ C := by rw [hC]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hcoef : ∀ (w : ℝ) (m : ℕ), 2 ≤ w → m < k →
      ‖resCoeff k (Aw k h w) m - resCoeff k (A k h) m‖ ≤ C * (Real.log w ^ (k - 1) / w) := by
    intro w m hw hm
    have hL : 0 ≤ Real.log w ^ (k - 1) / w := by
      have : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
      have : 0 < w := by linarith
      positivity
    rcases le_or_gt W0 w with hW | hW
    · calc _ ≤ C0 * Real.log w ^ (k - 1) / w := hC0 w m hW hm
        _ = C0 * (Real.log w ^ (k - 1) / w) := by ring
        _ ≤ C * (Real.log w ^ (k - 1) / w) := mul_le_mul_of_nonneg_right hC0C hL
    · calc _ ≤ C1 * Real.log w ^ (k - 1) / w := hC1 w m hw hW.le hm
        _ = C1 * (Real.log w ^ (k - 1) / w) := by ring
        _ ≤ C * (Real.log w ^ (k - 1) / w) := mul_le_mul_of_nonneg_right hC1C hL
  refine ⟨k * C, fun w T hw _ => ?_⟩
  have hdiff : ResPoly k (Aw k h w) T - ResPoly k (A k h) T =
      ∑ j ∈ range k, (T : ℂ) ^ j / (j.factorial : ℂ) *
        (resCoeff k (Aw k h w) (k - 1 - j) - resCoeff k (A k h) (k - 1 - j)) := by
    simp only [ResPoly, ← Finset.sum_sub_distrib, mul_sub]
  rw [hdiff]
  have hL : 0 ≤ Real.log w ^ (k - 1) / w := by
    have : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
    have : 0 < w := by linarith
    positivity
  have hT1 : (1 : ℝ) ≤ 1 + |T| := by linarith [abs_nonneg T]
  calc ‖∑ j ∈ range k, (T : ℂ) ^ j / (j.factorial : ℂ) *
          (resCoeff k (Aw k h w) (k - 1 - j) - resCoeff k (A k h) (k - 1 - j))‖
      ≤ ∑ j ∈ range k, ‖(T : ℂ) ^ j / (j.factorial : ℂ) *
          (resCoeff k (Aw k h w) (k - 1 - j) - resCoeff k (A k h) (k - 1 - j))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range k, (1 + |T|) ^ (k - 1) * (C * (Real.log w ^ (k - 1) / w)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjk : j < k := Finset.mem_range.mp hj
        rw [norm_mul]
        have hTj : ‖(T : ℂ) ^ j / (j.factorial : ℂ)‖ ≤ (1 + |T|) ^ (k - 1) := by
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
          calc |T| ^ j / (j.factorial : ℝ) ≤ |T| ^ j := div_le_self (by positivity) hf
            _ ≤ (1 + |T|) ^ j := pow_le_pow_left₀ (abs_nonneg _) (by linarith) j
            _ ≤ (1 + |T|) ^ (k - 1) := pow_le_pow_right₀ hT1 (by omega)
        exact mul_le_mul hTj (hcoef w (k - 1 - j) hw (by omega)) (norm_nonneg _) (by positivity)
    _ = k * C * Real.log w ^ (k - 1) / w * (1 + |T|) ^ (k - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring


end TitchRootTail
