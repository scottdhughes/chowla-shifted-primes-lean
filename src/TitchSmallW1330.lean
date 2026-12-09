import TitchPlan

namespace TitchSmallW1330
open Finset Titch

lemma aw_floor (k : ℕ) (h : ℤ) (w : ℝ) :
    Aw k h w = Aw k h (⌊w⌋₊ : ℝ) := by
  funext s
  simp [Aw]

lemma smallW_all (k : ℕ) (h : ℤ) (W1 : ℝ) :
    ∃ C : ℝ, ∀ (w : ℝ) (m : ℕ), 2 ≤ w → w ≤ W1 → m < k →
      ‖resCoeff k (Aw k h w) m - resCoeff k (A k h) m‖ ≤
        C * Real.log w ^ (k - 1) / w := by
  let R : ℝ := max 2 W1
  let B : ℝ := ∑ a ∈ range (⌊R⌋₊ + 1), ∑ j ∈ range k,
    ‖resCoeff k (Aw k h (a : ℝ)) j - resCoeff k (A k h) j‖
  have hB : 0 ≤ B := by positivity
  have hp : 0 < Real.log 2 ^ (k - 1) := pow_pos (Real.log_pos (by norm_num)) _
  refine ⟨B * R / Real.log 2 ^ (k - 1), ?_⟩
  intro w m hw hwR hm
  have hw0 : 0 < w := by linarith
  have hwR' : w ≤ R := hwR.trans (le_max_right _ _)
  have hf : ⌊w⌋₊ ∈ range (⌊R⌋₊ + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hwR'))
  have hb : ‖resCoeff k (Aw k h w) m - resCoeff k (A k h) m‖ ≤ B := by
    rw [aw_floor k h w]
    have hi : ‖resCoeff k (Aw k h (⌊w⌋₊ : ℝ)) m - resCoeff k (A k h) m‖ ≤
        ∑ j ∈ range k, ‖resCoeff k (Aw k h (⌊w⌋₊ : ℝ)) j - resCoeff k (A k h) j‖ :=
      single_le_sum (f := fun j => ‖resCoeff k (Aw k h (⌊w⌋₊ : ℝ)) j - resCoeff k (A k h) j‖) (fun j _ => norm_nonneg _) (mem_range.mpr hm)
    apply hi.trans
    change _ ≤ ∑ a ∈ range (⌊R⌋₊ + 1), ∑ j ∈ range k,
      ‖resCoeff k (Aw k h (a : ℝ)) j - resCoeff k (A k h) j‖
    apply single_le_sum (f := fun a : ℕ => ∑ j ∈ range k,
      ‖resCoeff k (Aw k h (a : ℝ)) j - resCoeff k (A k h) j‖) _ hf
    intro a ha
    exact sum_nonneg (fun j _ => norm_nonneg _)
  have hlog : Real.log 2 ^ (k - 1) ≤ Real.log w ^ (k - 1) := by
    gcongr
  apply hb.trans
  apply (le_div_iff₀ hw0).2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).2
  calc
    B * w * Real.log 2 ^ (k - 1) ≤ B * R * Real.log w ^ (k - 1) := by gcongr

 theorem smallW : TitchPlan.SmallW := by
  intro k h _ _ W1
  exact smallW_all k h W1

end TitchSmallW1330
