import CramerPlan

/-!
# Local proof (NOT submitted): `CramerPlan.RangeBound` from `CramerPlan.MarkedBound`,
`CramerPlan.UnmarkedBound` and `CramerPlan.Params`, taken as hypotheses (step 0's choice of parameters,
the split `1 = 1_{ϖ ≥ K0} + 1_{ϖ < K0}`, and the exponent bookkeeping `-γ0 + ε ≤ -1/2 + η`).
-/

namespace CramerRootRange

open Finset

theorem rangeBound_of (hMB : CramerPlan.MarkedBound) (hUB : CramerPlan.UnmarkedBound)
    (hPa : CramerPlan.Params) : CramerPlan.RangeBound := by
  intro hCof hV
  obtain ⟨B, hB⟩ := hMB hCof hV
  refine ⟨B, ?_⟩
  intro η fa ν hη0 hη1 hfa hν
  obtain ⟨θ, θ', κ, c, hc, hκ, hκθ, hθθ', hcon, hγ⟩ := hPa η hη0 hη1
  have hθ1 : θ < 1 := by linarith
  obtain ⟨K0, _hK0, hK⟩ := hB c κ θ θ' fa hc hκ hκθ hθθ' hcon hfa
  obtain ⟨C1, x1, h1⟩ := hK ν hν
  set γ0 : ℝ := MobPlan.gam0 c κ θ with hγ0
  set ε : ℝ := (γ0 - (1 / 2 - η)) / 2 with hε
  have hε0 : 0 < ε := by simp only [hε]; linarith
  obtain ⟨C2, x2, h2⟩ := hUB hV c κ θ fa ν K0 ε hc hκ hκθ hθ1 hfa hν hε0
  refine ⟨|C1| + |C2|, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx y hy1 hy2 f w hf hw1 hw2
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Real.rpow_nonneg hxpos.le _) (by norm_num)) hy1
  set L := Real.log x with hL
  set N : ℕ → ℕ := fun n => (((fa : ℤ) * (n : ℤ) + ν).toNat) with hN
  set v : ℕ → ℕ := fun n => Amp.varpi (MobPlan.bands x κ θ c) (N n) with hv
  set g : ℕ → ℂ := fun n => Mob.atInt f ((fa : ℤ) * (n : ℤ) + ν) with hg
  set d : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - Cof2.Lw w n with hd
  have hsplit : ∀ n, ((d n : ℝ) : ℂ) * g n =
      ((d n : ℝ) : ℂ) * (if K0 ≤ v n then g n else 0) +
        ((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0) := by
    intro n
    by_cases h : K0 ≤ v n
    · have h' : ¬ v n < K0 := not_lt.mpr h
      simp [h, h']
    · have h' : v n < K0 := not_le.mp h
      simp [h, h']
  have hsum : ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * g n =
      ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if K0 ≤ v n then g n else 0) +
        ∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => hsplit n)
  have hA := h1 x hx1 y hy1 hy2 f w hf hw1 hw2
  have hBd := h2 x hx2 y hy1 hy2 w hw2
  -- the unmarked part, absolutely
  have hU : ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0)‖ ≤
      C2 * y * L ^ (-γ0 + ε) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ‖((d n : ℝ) : ℂ) * (if v n < K0 then g n else 0)‖ ≤
        if v n < K0 then ArithmeticFunction.vonMangoldt n + Cof2.Lw w n else 0 := by
      intro n _
      have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hLw0 : 0 ≤ Cof2.Lw w n := by
        unfold Cof2.Lw
        apply mul_nonneg
        · unfold Rough.cZ
          apply Finset.prod_nonneg
          intro p hp
          have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          apply div_nonneg <;> linarith
        · unfold ArcsMS.RZ; split_ifs <;> norm_num
      by_cases h : v n < K0
      · rw [if_pos h, if_pos h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hg1 : ‖g n‖ ≤ 1 := by
          simp only [hg]; unfold Mob.atInt; split_ifs
          · exact hf.2.2 _
          · simp
        have habs : |d n| ≤ ArithmeticFunction.vonMangoldt n + Cof2.Lw w n := by
          simp only [hd]; rw [abs_le]; constructor <;> linarith
        calc |d n| * ‖g n‖ ≤ (ArithmeticFunction.vonMangoldt n + Cof2.Lw w n) * 1 :=
              mul_le_mul habs hg1 (norm_nonneg _) (by linarith)
          _ = _ := by ring
      · rw [if_neg h, if_neg h]; simp
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_filter]
    exact hBd
  -- exponents
  have he1 : L ^ (-(3 / 4 : ℝ)) ≤ L ^ (-(1 / 2 : ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have he2 : L ^ (-γ0 + ε) ≤ L ^ (-(1 / 2 : ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by simp only [hε]; linarith)
  have hp1 : 0 ≤ L ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hp2 : 0 ≤ L ^ (-γ0 + ε) := Real.rpow_nonneg (by linarith) _
  have key : ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * g n‖ ≤
      (|C1| + |C2|) * y * L ^ (-(1 / 2 : ℝ) + η) := by
    rw [hsum]
    refine le_trans (norm_add_le _ _) ?_
    have hA' : ‖∑ n ∈ Ioc ⌊y⌋₊ ⌊2 * y⌋₊, ((d n : ℝ) : ℂ) * (if K0 ≤ v n then g n else 0)‖ ≤
        C1 * y * L ^ (-(3 / 4 : ℝ)) := hA
    have hC1 : C1 * y * L ^ (-(3 / 4 : ℝ)) ≤ |C1| * y * L ^ (-(1 / 2 : ℝ) + η) := by
      have := le_abs_self C1
      calc C1 * y * L ^ (-(3 / 4 : ℝ)) ≤ |C1| * y * L ^ (-(3 / 4 : ℝ)) := by gcongr
        _ ≤ |C1| * y * L ^ (-(1 / 2 : ℝ) + η) := by gcongr
    have hC2 : C2 * y * L ^ (-γ0 + ε) ≤ |C2| * y * L ^ (-(1 / 2 : ℝ) + η) := by
      have := le_abs_self C2
      calc C2 * y * L ^ (-γ0 + ε) ≤ |C2| * y * L ^ (-γ0 + ε) := by gcongr
        _ ≤ |C2| * y * L ^ (-(1 / 2 : ℝ) + η) := by gcongr
    linarith
  exact key

end CramerRootRange
