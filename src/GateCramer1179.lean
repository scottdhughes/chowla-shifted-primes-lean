import ParPlan

namespace GateCramer1179
theorem cramer_factor (c d x q : Real) : c*x*q+d*x*q = (c+d)*x*q := by ring
open Filter Finset

/-- Range membership, including the exact threshold max B0 1. -/
theorem cramer_range (B0 : ℝ) : ∀ᶠ x : ℝ in atTop,
    Real.log x ^ B0 ≤ Real.log x ^ max B0 1 ∧
      Real.log x ^ max B0 1 ≤ Real.exp (Real.log x ^ (1 / 2 : ℝ)) := by
  let B := max B0 1
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (one_div_pos.2 hB)
  filter_upwards [Real.tendsto_log_atTop.eventually hb,
    eventually_ge_atTop (Real.exp 1)] with x hx hxE
  have hL1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxE
  have hL0 : 0 < Real.log x := by linarith
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
  simp only [Real.norm_eq_abs, abs_of_nonneg hll,
    abs_of_nonneg (Real.rpow_nonneg hL0.le (1 / 2 : ℝ))] at hx
  have hl : Real.log (Real.log x) * B ≤ Real.log x ^ (1 / 2 : ℝ) := by
    apply (le_div_iff₀ hB).1
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hx
  exact ⟨Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _), by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.2 hl⟩

/-- Exact frozen step; eta is reduced internally when eta >= 1/2. -/
theorem cramerStep : ParPlan.CramerStep := by
  intro B0 h hCr hh hM η ν hη hν
  let δ := min η (1 / 4 : ℝ)
  have hd0 : 0 < δ := lt_min hη (by norm_num)
  have hdhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdη : δ ≤ η := min_le_left _ _
  obtain ⟨C1, X1, hC1⟩ := hCr δ 1 ν hd0 hdhalf (by norm_num) hν
  obtain ⟨C2, X2, hC2⟩ := hM δ ν hd0 hν
  let C := max (C1 + C2) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hfinal : ∀ᶠ x : ℝ in atTop,
      ‖∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * Mob.atInt h ((p : ℤ) + ν)‖ ≤
        C * x * Real.log x ^ (-(1 / 2 : ℝ) + η) := by
    filter_upwards [cramer_range B0, eventually_ge_atTop X1, eventually_ge_atTop X2,
      eventually_ge_atTop (Real.exp 1)] with x hr hx1 hx2 hxE
    have hx0 : 0 ≤ x := (Real.exp_pos 1).le.trans hxE
    have hL1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxE
    have hL0 : 0 ≤ Real.log x := by linarith
    have hc := hC1 x hx1 h (Real.log x ^ max B0 1) hh hr.1 hr.2
    simp only [Nat.cast_one, one_mul] at hc
    have hm := hC2 x hx2
    calc
      _ ≤ ‖(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * Mob.atInt h ((p : ℤ) + ν)) -
          ∑ n ∈ Icc 1 ⌊x⌋₊, (Cof2.Lw (Real.log x ^ max B0 1) n : ℂ) * Mob.atInt h ((n : ℤ) + ν)‖ +
          ‖∑ n ∈ Icc 1 ⌊x⌋₊, (Cof2.Lw (Real.log x ^ max B0 1) n : ℂ) * Mob.atInt h ((n : ℤ) + ν)‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ C1 * x * Real.log x ^ (-(1 / 2 : ℝ) + δ) +
          C2 * x * Real.log x ^ (-(1 / 2 : ℝ) + δ) := add_le_add hc hm
      _ = (C1 + C2) * x * Real.log x ^ (-(1 / 2 : ℝ) + δ) := cramer_factor _ _ _ _
      _ ≤ C * x * Real.log x ^ (-(1 / 2 : ℝ) + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
          (Real.rpow_nonneg hL0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (mul_nonneg hC0 hx0)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hfinal
  exact ⟨C, X, hX⟩

theorem main : ParPlan.CramerStep := cramerStep

end GateCramer1179
