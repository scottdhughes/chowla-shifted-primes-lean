import FormsBandTwist1019

open scoped BigOperators
open Finset
namespace MobProbe1019

lemma modulus_one_mass_control :
    (∑ r ∈ (range 1).filter (fun r : ℕ => Nat.Coprime r 1),
      ∑ ψ : DirichletCharacter ℂ 1,
        ‖((Nat.totient 1 : ℂ))⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod 1))‖) = 1 := by
  simpa using coefficient_mass_exact 1 (by omega)

lemma nonunit_orthogonality_fails_control :
    (∑ ψ : DirichletCharacter ℂ 4,
      ((Nat.totient 4 : ℂ))⁻¹ * (starRingEnd ℂ) (ψ (2 : ZMod 4)) * ψ (2 : ZMod 4)) = 0 := by
  apply sum_eq_zero
  intro ψ _
  have hu : ¬ IsUnit (2 : ZMod 4) := by
    rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl, ZMod.isUnit_iff_coprime]
    norm_num
  rw [ψ.map_nonunit hu]
  simp

end MobProbe1019
