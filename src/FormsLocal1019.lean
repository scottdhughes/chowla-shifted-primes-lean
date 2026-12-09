import FormsDetector1019
import FormsArithmetic1019
import FormsControls1019

open scoped BigOperators
open Finset
namespace MobProbe1019
open MobPlan

lemma atInt_cut_inactive (g : ℕ → ℂ) (t : ℤ) (ht : 0 < t) : Mob.atInt g t = g t.toNat := by
  simp only [Mob.atInt, ht, ite_true]

lemma atInt_cut_zero (g : ℕ → ℂ) (t : ℤ) (ht : t ≤ 0) : Mob.atInt g t = 0 := by
  simp only [Mob.atInt, not_lt.mpr ht, ite_false]

theorem formsReduction : MobPlan.FormsReduction := by
  intro a1 a2 b1 b2 ha1 ha2
  refine ⟨coefficient_mass_bound a2 ha2, ?_⟩
  intro X hdisj hband ξ γ g Y1 Y2 hlow
  have ha : 0 < a1 := by omega
  have hq : 0 < a2 := by omega
  have hd : 0 < dil a1 a2 := dil_pos a1 a2 ha1 ha2
  have he : 0 < dil a2 a1 := dil_pos a2 a1 ha2 ha1
  have hrel : dil a1 a2 * a2 = dil a2 a1 * a1 := dil_relation a1 a2 ha1
  let I : Finset ℤ := Ioc ((a1 : ℤ) * (Y1 : ℤ) + b1) ((a1 : ℤ) * (Y2 : ℤ) + b1)
  let M : ℤ → ℕ := fun t => (((dil a2 a1 : ℤ) * t - Delta a1 a2 b1 b2).toNat)
  calc
    _ = ∑ t ∈ I, Mob.atInt g t *
        (if dil a1 a2 ∣ M t ∧ (((M t / dil a1 a2 : ℕ) : ℤ) ≡ b2 [ZMOD (a2 : ℤ)])
        then TypeI.Fb X (EngineEnd.sig ξ) γ (M t / dil a1 a2) else 0) := by
      exact affine_reindex a1 a2 (dil a1 a2) (dil a2 a1) b1 b2 Y1 Y2 ha hd he hq hrel hlow
        (Mob.atInt g) (TypeI.Fb X (EngineEnd.sig ξ) γ)
    _ = ∑ t ∈ I, Mob.atInt g t *
        (∑ r ∈ (range a2).filter (fun r : ℕ => Nat.Coprime r a2),
          ∑ ψ : DirichletCharacter ℂ a2,
            ((a2.totient : ℂ)⁻¹ * (starRingEnd ℂ) (ψ (r : ZMod a2))) *
              TypeI.Fb X (EngineEnd.sig (xiPsi ξ ψ)) (gamR (dil a1 a2) a2 b2 r γ) (M t)) := by
      apply sum_congr rfl
      intro t _
      rw [fb_character_expansion X a2 ha2 hdisj hband ξ γ (dil a1 a2) (M t) b2]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      apply sum_congr rfl
      intro ψ _
      apply sum_congr rfl
      intro t _
      ring


end MobProbe1019
