import SqTwistPlan

/-!
# Root of `Sq.MainPsi` (n3) from the plan statements `PsiConv` (n22), `CharLogSum` (n23), `PsiCore` (n24)

Fix `A > 0`; `C` from `PsiCore` at `A`, `S` from `SWIK` at `A + 2`; witness `max C 0 * (max S 0 + 2)`.
For `q > 2` and primitive `χ`: `χ ≠ 1` (conductor `q ≠ 1`); `a = χ μ`, `c = χ log`, `K = max S 0 * √q`,
`B = 2 q`; rewrite the `χ Λ` sum with `PsiConv`; then `√q ≤ q`.
-/

namespace Fable1391Root

open Finset

theorem mainPsi_of (hConv : SqTwistPlan.PsiConv) (hLog : SqTwistPlan.CharLogSum)
    (hCore : SqTwistPlan.PsiCore) : Sq.MainPsi := by
  intro hSWIK A hA
  obtain ⟨C, hC⟩ := hCore A hA
  obtain ⟨S, hS⟩ := hSWIK (A + 2) (by linarith)
  refine ⟨max C 0 * (max S 0 + 2), ?_⟩
  intro q χ hq hprim x hx
  have hq1 : (1 : ℕ) ≤ q := by omega
  have : NeZero q := ⟨by omega⟩
  have hχ : χ ≠ 1 := by
    intro h1
    have hc1 : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h1
    have hcq : χ.conductor = q := hprim
    omega
  set a : ℕ → ℂ := fun n => χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ) with ha_def
  set c : ℕ → ℂ := fun n => χ n * ((Real.log n : ℝ) : ℂ) with hc_def
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hsq0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hK : 0 ≤ max S 0 * Real.sqrt (q : ℝ) := mul_nonneg (le_max_right _ _) hsq0
  have hB : 0 ≤ 2 * (q : ℝ) := by positivity
  have ha : ∀ n : ℕ, ‖a n‖ ≤ 1 := by
    intro n
    simp only [ha_def, norm_mul]
    have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ (n : ZMod q)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have hc : ∀ m : ℕ, ‖c m‖ ≤ Real.log m := by
    intro m
    simp only [hc_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hl : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
    rw [abs_of_nonneg hl]
    calc ‖χ (m : ZMod q)‖ * Real.log m ≤ 1 * Real.log m := mul_le_mul_of_nonneg_right h1 hl
      _ = Real.log m := one_mul _
  have hM : ∀ u : ℝ, 2 ≤ u → ‖∑ d ∈ Icc 1 ⌊u⌋₊, a d‖ ≤
      (max S 0 * Real.sqrt q) * u * Real.log u ^ (-(A + 2)) := by
    intro u hu
    have h := hS q χ hq hprim u hu
    have hnn : 0 ≤ Real.sqrt (q : ℝ) * u * Real.log u ^ (-(A + 2)) := by
      have hu0 : 0 ≤ u := by linarith
      have hl : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      exact mul_nonneg (mul_nonneg hsq0 hu0) (Real.rpow_nonneg hl _)
    calc ‖∑ d ∈ Icc 1 ⌊u⌋₊, a d‖ ≤ S * Real.sqrt q * u * Real.log u ^ (-(A + 2)) := h
      _ = S * (Real.sqrt q * u * Real.log u ^ (-(A + 2))) := by ring
      _ ≤ max S 0 * (Real.sqrt q * u * Real.log u ^ (-(A + 2))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
      _ = (max S 0 * Real.sqrt q) * u * Real.log u ^ (-(A + 2)) := by ring
  have hT : ∀ y : ℝ, 1 ≤ y → ‖∑ m ∈ Icc 1 ⌊y⌋₊, c m‖ ≤ (2 * (q : ℝ)) * Real.log y := by
    intro y hy
    exact hLog q χ hq1 hχ y hy
  have key := hC a c (max S 0 * Real.sqrt q) (2 * (q : ℝ)) hK hB ha hc hM hT x hx
  have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ z ∈ n.divisorsAntidiagonal, a z.1 * c z.2 := by
    apply Finset.sum_congr rfl
    intro n _
    exact hConv q χ n
  rw [hsum]
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hxL : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hx0 hL
  have hsqq : Real.sqrt (q : ℝ) ≤ q := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hKB : max S 0 * Real.sqrt q + 2 * (q : ℝ) ≤ (max S 0 + 2) * q := by
    have := mul_le_mul_of_nonneg_left hsqq (le_max_right S 0)
    nlinarith
  have hKB0 : 0 ≤ max S 0 * Real.sqrt q + 2 * (q : ℝ) := add_nonneg hK hB
  calc ‖∑ n ∈ Icc 1 ⌊x⌋₊, ∑ z ∈ n.divisorsAntidiagonal, a z.1 * c z.2‖
      ≤ C * (max S 0 * Real.sqrt q + 2 * (q : ℝ)) * x * Real.log x ^ (-A) := key
    _ = C * ((max S 0 * Real.sqrt q + 2 * (q : ℝ)) * (x * Real.log x ^ (-A))) := by ring
    _ ≤ max C 0 * ((max S 0 * Real.sqrt q + 2 * (q : ℝ)) * (x * Real.log x ^ (-A))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hKB0 hxL)
    _ ≤ max C 0 * (((max S 0 + 2) * q) * (x * Real.log x ^ (-A))) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right hKB hxL
    _ = max C 0 * (max S 0 + 2) * (q : ℝ) * x * Real.log x ^ (-A) := by ring

end Fable1391Root
