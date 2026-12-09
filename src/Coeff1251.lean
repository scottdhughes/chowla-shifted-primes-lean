import WeightedPlan

namespace Sol1251Coeff
open Finset

theorem sig_project (ξ : ℕ → ℂ) :
    EngineEnd.sig (fun p : ℕ => if p.Prime then ξ p else 0) = EngineEnd.sig ξ := by
  classical
  funext n
  apply prod_congr rfl
  intro p hp
  simp [(Nat.mem_primeFactors.mp hp).1]

theorem xi_bound (q : ℕ) (ψ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (B : ℝ)
    (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ B) (p : ℕ) : ‖MobPlan.xiPsi ξ ψ p‖ ≤ B := by
  calc
    ‖MobPlan.xiPsi ξ ψ p‖ = ‖ξ p‖ * ‖ψ (p : ZMod q)‖ := norm_mul _ _
    _ ≤ ‖ξ p‖ * 1 := mul_le_mul_of_nonneg_left (ψ.norm_le_one _) (norm_nonneg _)
    _ ≤ B := by simpa using hξ p

theorem gamma_bound (hDC : WPlan.DCFacts) (C a1' a2 r : ℕ) (b2 : ℤ) (γ : ℕ → ℂ)
    (hC : 1 ≤ C) (hγ : ∀ h : ℕ, 1 ≤ h → ‖γ h‖ ≤ (TypeI.tau C h : ℝ))
    (h : ℕ) (hh : 1 ≤ h) : ‖MobPlan.gamR a1' a2 b2 r γ h‖ ≤ (TypeI.tau C h : ℝ) := by
  classical
  unfold MobPlan.gamR
  split_ifs with hd
  · have ha : 1 ≤ a1' := by
      have hn : a1' ≠ 0 := by
        intro hz
        have : h = 0 := by simpa [hz] using hd.1
        omega
      omega
    have hq : 1 ≤ h / a1' := Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) ha
    have hm := hDC.2.2.2.1 C (h / a1') a1' hC hq ha
    rw [Nat.div_mul_cancel hd.1] at hm
    exact (hγ _ hq).trans (by exact_mod_cast hm)
  · simp only [norm_zero]
    positivity

theorem main (hDC : WPlan.DCFacts) : WPlan.CoeffBounds := by
  exact ⟨sig_project, xi_bound, gamma_bound hDC⟩

end Sol1251Coeff
