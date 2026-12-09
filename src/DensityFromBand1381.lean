import SqTwistDefs

/-!
# `Sq.DensityBody` from `Sq.BandBody` (SqTwist, node n6 from node n5)

For `2 ≤ y < y'` put `w = log y` (so `w ≥ log 2 > 0`) and `c = log y' / log y` (so `c > 1`).
Then `c * w = log y'`, `exp (c * w) = y'` and `exp w = y`, so `Sq.bBand c w` is, term for term,
the sum of `Sq.Density` (same `Finset`: `Icc 1 ⌊y'⌋₊` filtered by `p.Prime ∧ y < p`).
`Sq.BandBody` gives `bBand c w ≥ (1/2) log c - C / w ≥ (1/2) log c - max C 0 / log 2`,
so `E0 = max C 0 / log 2 ≥ 0` works for every `x`.
-/

namespace DensityFromBand1381

open Finset

theorem densityBody_of_bandBody (h : Sq.BandBody) : Sq.DensityBody := by
  obtain ⟨C, hC⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max C 0 / Real.log 2, div_nonneg (le_max_right _ _) hlog2.le, ?_⟩
  intro x
  unfold Sq.Density
  intro y y' hy hyy' _hy'x
  have hy0 : 0 < y := by linarith
  have hy'0 : 0 < y' := by linarith
  have hlogy : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlog2 hlogy
  have hlogyy' : Real.log y < Real.log y' := Real.log_lt_log hy0 hyy'
  have hc1 : 1 ≤ Real.log y' / Real.log y := by
    rw [le_div_iff₀ hlogy_pos]
    linarith
  have hcw : Real.log y' / Real.log y * Real.log y = Real.log y' := by
    field_simp
  have key := hC (Real.log y' / Real.log y) (Real.log y) hc1 hlogy
  have hband : Sq.bBand (Real.log y' / Real.log y) (Real.log y) =
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), Sq.b q / (q : ℝ) := by
    unfold Sq.bBand
    rw [hcw, Real.exp_log hy'0, Real.exp_log hy0]
  have hlow : 1 / 2 * Real.log (Real.log y' / Real.log y) - C / Real.log y ≤
      Sq.bBand (Real.log y' / Real.log y) (Real.log y) := by
    have := (abs_le.mp key).1
    linarith
  have hCw : C / Real.log y ≤ max C 0 / Real.log 2 := by
    calc C / Real.log y ≤ max C 0 / Real.log y := by
          gcongr
          exact le_max_left _ _
      _ ≤ max C 0 / Real.log 2 :=
          div_le_div_of_nonneg_left (le_max_right _ _) hlog2 hlogy
  rw [← hband]
  linarith

end DensityFromBand1381
