import ParPlan

/-! Local root for `Par.MainPi`: assumes exactly one frozen statement, `ParPlan.ChebLower`. -/

namespace Root1174

open Finset

theorem mainPi_of (hCL : ParPlan.ChebLower) : Par.MainPi := by
  intro h hh η ν hη hν
  obtain ⟨c, hc, hcl⟩ := hCL
  obtain ⟨C, x0, hC⟩ := hh η ν hη hν
  refine ⟨max C 0 / c, max x0 3, fun x hx => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hL1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hxpos]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    linarith
  have hLpos : 0 < Real.log x := by linarith
  have hpi := hcl x (by linarith)
  -- x L^{-3/2+η} = (x / L) * L^{-1/2+η}
  have hsplit : Real.log x ^ (-(3 / 2 : ℝ) + η) = Real.log x ^ (-(1 / 2 : ℝ) + η) / Real.log x := by
    rw [show (-(3 / 2 : ℝ) + η) = (-(1 / 2 : ℝ) + η) - 1 by ring, Real.rpow_sub hLpos, Real.rpow_one]
  have hr0 : 0 ≤ Real.log x ^ (-(1 / 2 : ℝ) + η) := (Real.rpow_pos_of_pos hLpos _).le
  have hK0 : 0 ≤ max C 0 := le_max_right _ _
  calc ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Mob.atInt h ((p : ℤ) + ν)‖
      ≤ C * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := hC x hx0
    _ ≤ max C 0 * x * Real.log x ^ (-(3 / 2 : ℝ) + η) := by
        gcongr
        exact le_max_left _ _
    _ = (max C 0 / c) * (c * x / Real.log x) * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
        rw [hsplit]; field_simp
    _ ≤ (max C 0 / c) * (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
        gcongr

end Root1174
