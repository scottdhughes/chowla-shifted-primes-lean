import Moduli2Plan

/-!
# Root of Moduli2: `Moduli2.Main` from the four intermediates (i)-(iv) of `Moduli2Plan`, with step (8)

Step (8): apply (iv) at `x / 2`; `π(⌊x⌋) ≤ (log 4 + 1) x / log x` for `x` large (Mathlib,
`Chebyshev.eventually_primeCounting_le one_pos`). `Body` holds with `c = (m/2)/(log 4 + 1)`.
-/

namespace Moduli2PlanRoot

open Filter

theorem main (hi : Moduli2Plan.OneTuple) (hii : Moduli2Plan.TupleSum) (hiii : Moduli2Plan.PrimePairs)
    (hiv : Moduli2Plan.LargeCount) : Moduli2.Main := by
  intro hcof hap hlower hdyadic hband
  have h4 : Moduli2Plan.LargeCountBody :=
    hiv (hiii hcof (hii (hi hap hlower hdyadic hband) hband))
  intro κ hκ
  obtain ⟨m, x4, hm, hx4⟩ := h4 κ hκ
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le one_pos)
  have hl4 : 0 < Real.log 4 + 1 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  refine ⟨(m / 2) / (Real.log 4 + 1), max (max (2 * x4) X) 4, div_pos (half_pos hm) hl4, ?_⟩
  intro x hx
  have hx4' : 2 * x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX : X ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx44 : (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  -- (iv) at `x / 2`
  have hhalf : x4 ≤ x / 2 := by linarith
  have hcount := hx4 (x / 2) hhalf
  have h2 : 2 * (x / 2) = x := by ring
  rw [h2] at hcount
  have hsub : (((Moduli2.good κ x).filter fun p : ℕ => x / 2 < (p : ℝ)).card : ℝ) ≤
      ((Moduli2.good κ x).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  -- logarithms
  have hlhalf : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlle : Real.log (x / 2) ≤ Real.log x :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq : Real.log (x / 2) ^ 2 ≤ Real.log x ^ 2 := by
    have := mul_le_mul hlle hlle hlhalf.le hlx.le
    nlinarith
  have hmain : m * (x / 2) / Real.log x ^ 2 ≤ ((Moduli2.good κ x).card : ℝ) := by
    have h1 : m * (x / 2) / Real.log x ^ 2 ≤ m * (x / 2) / Real.log (x / 2) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    linarith
  -- Chebyshev
  have hpi := hX x hxX
  have hstep : (m / 2) / (Real.log 4 + 1) * (Nat.primeCounting ⌊x⌋₊ : ℝ) / Real.log x ≤
      (m / 2) / (Real.log 4 + 1) * ((Real.log 4 + 1) * x / Real.log x) / Real.log x := by
    apply div_le_div_of_nonneg_right _ hlx.le
    exact mul_le_mul_of_nonneg_left hpi (div_pos (half_pos hm) hl4).le
  have heq : (m / 2) / (Real.log 4 + 1) * ((Real.log 4 + 1) * x / Real.log x) / Real.log x =
      m * (x / 2) / Real.log x ^ 2 := by
    field_simp
  linarith

end Moduli2PlanRoot
