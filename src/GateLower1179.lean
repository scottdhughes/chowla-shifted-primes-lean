import ParPlan

namespace GateLower1179
open Filter Finset
open scoped Topology

noncomputable def pi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

theorem pi_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ pi x := by
  have hx0 : 0 ≤ x := by linarith
  have hf : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).2 (by exact_mod_cast hx)
  have hp : 1 ≤ Nat.primeCounting ⌊x⌋₊ := by
    have := Nat.primeCounting_eq_zero_iff (n := ⌊x⌋₊)
    omega
  change (1 : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)
  exact_mod_cast hp

theorem chebLower_eventually : ∀ᶠ x : ℝ in atTop,
    (Real.log 2 / 2) * x / Real.log x ≤ pi x := by
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hb := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log (2 : ℝ) / 4 by positivity)
  filter_upwards [hb, eventually_ge_atTop (8 : ℝ)] with x hb hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hb' : Real.log x ≤ Real.log 2 / 4 * x := by
    simpa only [Real.norm_eq_abs, abs_of_pos hl, id_eq, abs_of_pos hx0] using hb
  have hl2 : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    apply Real.log_le_log (by linarith)
    linarith
  apply le_trans _ (Chebyshev.pi_ge' hx1)
  apply div_le_div_of_nonneg_right _ hl.le
  nlinarith

theorem ChebLower : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
    c * x / Real.log x ≤ pi x := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 chebLower_eventually
  let T : ℝ := max X 2
  let c : ℝ := min (Real.log 2 / 2) (Real.log 2 / T)
  have hT : 2 ≤ T := le_max_right _ _
  have hT0 : 0 < T := by linarith
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxT : T ≤ x
  · apply le_trans _ (hX x ((le_max_left X 2).trans hxT))
    gcongr
    exact min_le_left _ _
  · have hxT' : x ≤ T := (not_le.1 hxT).le
    have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    apply le_trans _ (pi_ge_one hx)
    apply (div_le_iff₀ hl).2
    have hcT : c * T ≤ Real.log 2 := (le_div_iff₀ hT0).1 (min_le_right _ _)
    nlinarith

theorem main : ParPlan.ChebLower := ChebLower

end GateLower1179
