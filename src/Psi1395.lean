import BadPrimes1395
namespace T3Psi1395
open Finset ArithmeticFunction

lemma log_bound (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      Real.log x ≤ K * x * Real.log x ^ (-A) := by
  refine ⟨(A + 1) ^ (A + 1), by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hB : 0 < A + 1 := by linarith
  have he : 0 < (A + 1)⁻¹ := inv_pos.mpr hB
  have h := Real.log_le_rpow_div hx0.le he
  have hp := Real.rpow_le_rpow hL.le h hB.le
  rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx0.le, inv_inv, inv_mul_cancel₀ hB.ne', Real.rpow_one] at hp
  have hxL : Real.log x ^ (A + 1) * Real.log x ^ (-A) = Real.log x := by
    rw [← Real.rpow_add hL]
    norm_num
  have hh := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hL.le (-A))
  rw [hxL] at hh
  simpa [mul_comm, mul_left_comm, mul_assoc] using hh

lemma conductor_gt_two (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q)
    (hc : χ.conductor ≠ 1) : 2 < χ.conductor := by
  haveI : NeZero q := ⟨by omega⟩
  have h0 := χ.conductor_ne_zero
  have h2 : χ.conductor ≠ 2 := by
    intro he
    have hp := χ.primitiveCharacter_isPrimitive
    generalize χ.primitiveCharacter = ψ at hp
    revert ψ
    rw [he]
    intro ψ hp
    have hψ : ψ = 1 := by
      ext a
      have ha : a = 1 := Subsingleton.elim _ _
      subst ha
      simp
    rw [hψ, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
    norm_num at hp
  omega

 theorem main : SqTwistPlan.PsiNonprincipal := by
  intro hPsi A hA
  obtain ⟨C, hC⟩ := hPsi A hA
  obtain ⟨K, hK, hKx⟩ := log_bound A hA
  refine ⟨max C 0 + K, ?_⟩
  intro q χ hq hc x hx
  haveI : NeZero q := ⟨by omega⟩
  have hcond := conductor_gt_two q χ hq hc
  have hcle : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hcleR : (χ.conductor : ℝ) ≤ q := by exact_mod_cast hcle
  have hprim := hC χ.conductor χ.primitiveCharacter hcond χ.primitiveCharacter_isPrimitive x hx
  have herr := T3Bad1395.primitive_error q χ hq x hx
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hfac : 0 ≤ x * Real.log x ^ (-A) := by positivity
  have hp : ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ.primitiveCharacter n * (vonMangoldt n : ℂ)‖ ≤
      max C 0 * (q : ℝ) * x * Real.log x ^ (-A) := by
    apply hprim.trans
    have hCq : C * (χ.conductor : ℝ) ≤ max C 0 * (q : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hcleR (le_max_right C 0))
    nlinarith [mul_le_mul_of_nonneg_right hCq hfac]
  have hk := mul_le_mul_of_nonneg_left (hKx x hx) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have htri := norm_le_norm_sub_add
    (∑ n ∈ Icc 1 ⌊x⌋₊, χ n * (vonMangoldt n : ℂ))
    (∑ n ∈ Icc 1 ⌊x⌋₊, χ.primitiveCharacter n * (vonMangoldt n : ℂ))
  nlinarith
end T3Psi1395
