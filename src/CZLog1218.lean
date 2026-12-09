import TruncPlan

/-!
# CZLog1218: `TruncPlan.RecipAbs → TruncPlan.CZExp → TruncPlan.CZLog` (n58 from n54, n57; Trunc). Imports only the frozen `TruncPlan`.

`D = exp(1 + D_R)` with `D_R` the constant of RecipAbs. For `L ≥ 1`, `w ≤ e^L`: `e^L ≥ L + 1 ≥ 2`; the primes
`≤ w` are among the primes `≤ e^L` (`⌊w⌋ ≤ ⌊e^L⌋`), so `∑_{p ≤ w} 1/p ≤ ∑_{p ≤ e^L} 1/p ≤ log log e^L + D_R =
log L + D_R`, and CZExp gives `cZ w ≤ exp(1 + log L + D_R) = e^{1 + D_R} L`. Holds for every real `w ≤ e^L`
(also `w < 2`, where `cZ w = 1`).
-/

namespace Opus1218S2

open Finset

theorem czLog_of (hR : TruncPlan.RecipAbs) (hE : TruncPlan.CZExp) : TruncPlan.CZLog := by
  obtain ⟨D, hD⟩ := hR
  refine ⟨Real.exp (1 + D), ?_⟩
  intro L w hL hw
  have hLpos : 0 < L := by linarith
  have hy2 : (2 : ℝ) ≤ Real.exp L := by
    have := Real.add_one_le_exp L
    linarith
  have hmono : ∑ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Icc 1 ⌊Real.exp L⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hw)⟩, hp.2⟩
    · intro p _ _
      positivity
  have hS : ∑ p ∈ (Icc 1 ⌊Real.exp L⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log L + D := by
    have h := hD (Real.exp L) hy2
    rw [Real.log_exp] at h
    have := (abs_le.mp h).2
    linarith
  calc Rough.cZ w ≤ Real.exp (1 + ∑ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := hE w
    _ ≤ Real.exp (1 + (Real.log L + D)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = Real.exp (1 + D) * L := by
      rw [show (1 : ℝ) + (Real.log L + D) = (1 + D) + Real.log L by ring, Real.exp_add,
        Real.exp_log hLpos]

end Opus1218S2
