import Mathlib

namespace MuPrice1048

theorem primitive_agrees {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : n.Coprime q) : χ.primitiveCharacter n = χ n := by
  simpa only [Int.cast_natCast] using
    χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)

theorem primitive_with_mask {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ n = if n.Coprime q then χ.primitiveCharacter n else 0 := by
  classical
  by_cases hn : n.Coprime q
  · simp [hn, primitive_agrees χ hn]
  · rw [ite_eq_right hn]
    exact χ.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hn)

theorem primitive_data {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    0 < χ.conductor ∧ χ.conductor ∣ q ∧ χ.primitiveCharacter.IsPrimitive :=
  ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive⟩

theorem level_two_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  ext a
  have ha : a = 1 := by
    have : (a : ZMod 2) = 0 ∨ (a : ZMod 2) = 1 := by
      have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      exact this a
    rcases this with h | h
    · exact False.elim (a.ne_zero h)
    · exact Units.ext h
  simpa [ha] using (map_one χ)

theorem no_primitive_mod_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  rw [level_two_eq_one χ, DirichletCharacter.isPrimitive_def,
    DirichletCharacter.conductor_one]
  decide

theorem conductor_ne_two {q : ℕ} (χ : DirichletCharacter ℂ q) : χ.conductor ≠ 2 := by
  have hgeneral (f : ℕ) (ψ : DirichletCharacter ℂ f) (hp : ψ.IsPrimitive) : f ≠ 2 := by
    intro hf
    subst f
    exact no_primitive_mod_two ψ hp
  exact hgeneral χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive

theorem conductor_cases {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.conductor = 1 ∨ 2 < χ.conductor := by
  have hp := (primitive_data χ).1
  have hn := conductor_ne_two χ
  omega

theorem level_one_value (χ : DirichletCharacter ℂ 1) (n : ℕ) : χ n = 1 := by
  have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [this, map_one]

theorem level_one_sum (χ : DirichletCharacter ℂ 1) (s : Finset ℕ) :
    ‖∑ n ∈ s, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ =
      |∑ n ∈ s, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| := by
  simp_rw [level_one_value, one_mul]
  have hcast : (∑ n ∈ s, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      Complex.ofReal (∑ n ∈ s, ((ArithmeticFunction.moebius n : ℤ) : ℝ)) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

end MuPrice1048
