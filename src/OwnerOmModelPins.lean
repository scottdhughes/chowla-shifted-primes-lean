import OmModelDefs

/-!
# Audit proofs of the three pins of `OmModelDefs` (imports `OmModelDefs` only)

`zOmPin : OmModel.ZOmPin`, `zOmMultD : OmModel.ZOmMultD`, `shiftPin : OmModel.ShiftPin`.
-/

namespace OwnerOmModelPins

open Finset

theorem zOm_mul (z : ℂ) (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    OmModel.zOm z (m * n) = OmModel.zOm z m * OmModel.zOm z n := by
  unfold OmModel.zOm
  rw [ArithmeticFunction.cardFactors_mul hm hn, pow_add]

theorem zOm_norm (z : ℂ) (n : ℕ) (hz : ‖z‖ = 1) : ‖OmModel.zOm z n‖ = 1 := by
  unfold OmModel.zOm
  rw [norm_pow, hz, one_pow]

theorem zOmPin : OmModel.ZOmPin := by
  refine ⟨fun z => ⟨?_, ?_, ?_, ?_, ?_⟩, zOm_mul, zOm_norm⟩
  · simp [OmModel.zOm]
  · simp [OmModel.zOm]
  · simp [OmModel.zOm, ArithmeticFunction.cardFactors_apply]
  · simp [OmModel.zOm, ArithmeticFunction.cardFactors_apply]
  · simp [OmModel.zOm, ArithmeticFunction.cardFactors_apply]

theorem zOm_one (z : ℂ) : OmModel.zOm z 1 = 1 := by simp [OmModel.zOm]

theorem zOm_coprime (z : ℂ) (m n : ℕ) : OmModel.zOm z (m * n) = OmModel.zOm z m * OmModel.zOm z n ∨ m = 0 ∨ n = 0 := by
  by_cases hm : m = 0
  · exact Or.inr (Or.inl hm)
  by_cases hn : n = 0
  · exact Or.inr (Or.inr hn)
  exact Or.inl (zOm_mul z m n hm hn)

theorem zOm_mul_coprime (z : ℂ) (m n : ℕ) (h : Nat.Coprime m n) :
    OmModel.zOm z (m * n) = OmModel.zOm z m * OmModel.zOm z n := by
  rcases zOm_coprime z m n with h1 | h0 | h0
  · exact h1
  · subst h0
    have hn : n = 1 := by simpa using h
    subst hn
    simp [OmModel.zOm]
  · subst h0
    have hm : m = 1 := by simpa using h
    subst hm
    simp [OmModel.zOm]

theorem zOmMultD : OmModel.ZOmMultD := by
  intro z hz
  refine ⟨⟨zOm_one z, zOm_mul_coprime z, fun n => (zOm_norm z n hz).le⟩,
    ⟨zOm_one z, zOm_mul_coprime z⟩, ?_⟩
  intro n hn
  rw [zOm_norm z n hz]
  have hn0 : n ≠ 0 := by omega
  have h1 : TypeI.tau 1 n = 1 := by
    simp [TypeI.tau, ArithmeticFunction.zeta_apply, hn0]
  rw [h1]
  simp

theorem shiftPin : OmModel.ShiftPin := by
  refine ⟨fun n => ⟨by push_cast; ring, by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro f n
    unfold Mob.atInt
    have h : (0 : ℤ) < ((1 : ℕ) : ℤ) * (n : ℤ) + 2 := by positivity
    simp only [h, ite_true]
    congr 1
    omega
  · intro n
    have h4 : Cof2Plan.M0 1 2 = 4 := by simp [Cof2Plan.M0]
    rw [h4]
    have key : Nat.Coprime n 2 ↔ Odd n := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    constructor
    · intro h
      exact Nat.Coprime.pow_right 2 (key.mpr h)
    · intro h
      exact key.mp (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 4) h)
  · intro n
    simp [Nat.odd_add, parity_simps]
  · simp [Cof2Plan.M0]

end OwnerOmModelPins
