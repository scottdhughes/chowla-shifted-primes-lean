import SqTwistPlan

/-! Review of n8, proof module. Part B: the side remarks of n8, checked by proofs.
Reused and rechecked in a fresh namespace to prove the frozen TwistChi4 statement. -/

namespace T3Twist1395

open ArithmeticFunction

noncomputable abbrev κ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- B1 (n8, remark 3): the forward direction of the admissibility equivalence, at the
common level `4*q`, assuming ONLY `κ.conductor = 4` about χ₄. -/
theorem adm_forward (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hκ : κ.conductor = 4)
    (h1 : χ.conductor ≠ 1) (h4 : χ.conductor ≠ 4) :
    DirichletCharacter.changeLevel (Nat.dvd_mul_left q 4) χ ≠ 1 ∧
      DirichletCharacter.changeLevel (Nat.dvd_mul_left q 4) χ *
        DirichletCharacter.changeLevel (Nat.dvd_mul_right 4 q) κ ≠ 1 := by
  have : NeZero (4 * q) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  refine ⟨fun h => h1 ?_, fun h => h4 ?_⟩
  · rw [DirichletCharacter.changeLevel_eq_one_iff] at h
    exact DirichletCharacter.eq_one_iff_conductor_eq_one.mp h
  · have h' := eq_inv_of_mul_eq_one_left h
    have := congrArg DirichletCharacter.conductor h'
    rw [DirichletCharacter.conductor_inv, DirichletCharacter.conductor_changeLevel,
      DirichletCharacter.conductor_changeLevel, hκ] at this
    exact this

/-- B2 (n8, item 5): no primitive character of modulus 2. -/
theorem not_primitive_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  have hχ : χ = 1 := by
    ext a
    have : a = 1 := Subsingleton.elim _ _
    subst this
    simp
  subst hχ
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  norm_num

/-- B3: conductor of the complex χ₄ is 4 (n8 item 2b says no ready theorem; here is one). -/
theorem conductor_κ : κ.conductor = 4 := by
  have hd : κ.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level κ
  have hle : κ.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hd
  have h0 : κ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero κ
  have hne : κ ≠ 1 := by
    intro h
    have := congrArg (fun ψ : DirichletCharacter ℂ 4 => ψ (3 : ZMod 4)) h
    simp only [MulChar.ringHomComp_apply] at this
    have h3 : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    rw [h3, MulChar.one_apply (IsUnit.of_mul_eq_one (a := (3 : ZMod 4)) 3 (by decide))] at this
    norm_num at this
  have h1 : κ.conductor ≠ 1 := fun h => hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have h2 : κ.conductor ≠ 2 := by
    intro h2
    obtain ⟨h', χ₀, he⟩ := DirichletCharacter.factorsThrough_conductor κ
    have key : ∀ (d : ℕ) (hd : d ∣ 4) (ψ : DirichletCharacter ℂ d), d = 2 →
        DirichletCharacter.changeLevel hd ψ = 1 := by
      intro d hd ψ hd2
      subst hd2
      have : ψ = 1 := by
        ext a
        have : a = 1 := Subsingleton.elim _ _
        subst this
        simp
      rw [this, DirichletCharacter.changeLevel_one]
    exact hne (he.trans (key _ h' χ₀ h2))
  have h3 : κ.conductor ≠ 3 := by
    intro h3; rw [h3] at hd; norm_num at hd
  omega

/-- B5 (n8, the pointwise-product remark): the common-level product agrees with χ(n) κ(n)
for EVERY natural n (n = 0 included). -/
theorem product_pointwise (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (DirichletCharacter.changeLevel (Nat.dvd_mul_left q 4) χ *
        DirichletCharacter.changeLevel (Nat.dvd_mul_right 4 q) κ) (n : ZMod (4 * q)) =
      χ (n : ZMod q) * κ (n : ZMod 4) := by
  rw [MulChar.mul_apply]
  by_cases hc : Nat.Coprime n (4 * q)
  · have hc' : IsCoprime (n : ℤ) ((4 * q : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have e1 := χ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_left q 4) (a := (n : ℤ)) hc'
    have e2 := κ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_right 4 q) (a := (n : ℤ)) hc'
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2]
  · have hz : DirichletCharacter.changeLevel (Nat.dvd_mul_left q 4) χ (n : ZMod (4 * q)) = 0 := by
      apply MulChar.map_nonunit
      rwa [ZMod.isUnit_iff_coprime]
    rw [hz, zero_mul]
    -- n not coprime to 4q: either n even (κ n = 0) or gcd(n,q) > 1 (χ n = 0)
    by_cases h2 : Nat.Coprime n 4
    · have hq : ¬ Nat.Coprime n q := fun hq => hc (Nat.Coprime.mul_right h2 hq)
      have : χ (n : ZMod q) = 0 := by
        apply MulChar.map_nonunit
        rwa [ZMod.isUnit_iff_coprime]
      rw [this, zero_mul]
    · have : κ (n : ZMod 4) = 0 := by
        apply MulChar.map_nonunit
        rwa [ZMod.isUnit_iff_coprime]
      rw [this, mul_zero]

theorem twist : SqTwistPlan.TwistChi4 := by
  intro q χ hq hχ
  letI : NeZero q := ⟨by omega⟩
  letI : NeZero (4 * q) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne q)⟩
  refine ⟨DirichletCharacter.changeLevel (Nat.dvd_mul_left q 4) χ *
    DirichletCharacter.changeLevel (Nat.dvd_mul_right 4 q) κ, ?_, ?_⟩
  · intro h
    exact (adm_forward q χ conductor_κ hχ.1 hχ.2).2
      (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  · intro n
    exact product_pointwise q χ n

end T3Twist1395
