import ParPlan

namespace GateUpper1179
open Filter Finset
open scoped Topology

noncomputable def pi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem pi_le_x_add_one {x : ℝ} (hx : 0 ≤ x) : pi x ≤ x + 1 := by
  have h : Nat.primeCounting ⌊x⌋₊ ≤ ⌊x⌋₊ + 1 := Nat.count_le Nat.Prime
  have hh : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast h
  exact hh.trans (by gcongr; exact Nat.floor_le hx)

theorem chebUpper_eventually : ∀ᶠ x : ℝ in atTop,
    pi x ≤ (Real.log 4 + 1) * x / Real.log x :=
  Chebyshev.eventually_primeCounting_le (by norm_num)

theorem ChebUpper : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    pi x ≤ C * x / Real.log x := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 chebUpper_eventually
  let T : ℝ := max X 2
  let C : ℝ := max (Real.log 4 + 1) (2 * Real.log T)
  have hT : 2 ≤ T := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le (by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); linarith) (le_max_left _ _)
  refine ⟨C, hC, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxT : T ≤ x
  · exact (hX x ((le_max_left X 2).trans hxT)).trans (by
      gcongr; exact le_max_left _ _)
  · have hxT' : x ≤ T := (not_le.1 hxT).le
    have hlog : Real.log x ≤ Real.log T := Real.log_le_log hx0 hxT'
    have hpi : pi x ≤ 2 * x := (pi_le_x_add_one hx0.le).trans (by linarith)
    apply (le_div_iff₀ hl).2
    have hc : 2 * Real.log x ≤ C := (by nlinarith : 2 * Real.log x ≤ 2 * Real.log T).trans (le_max_right _ _)
    calc pi x * Real.log x ≤ (2 * x) * Real.log x := mul_le_mul_of_nonneg_right hpi hl.le
      _ ≤ C * x := by nlinarith

theorem main : ParPlan.ChebUpper := by
  obtain ⟨C, _, hC⟩ := ChebUpper
  exact ⟨C, hC⟩

end GateUpper1179
