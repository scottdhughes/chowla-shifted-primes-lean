import Mathlib

namespace MuPrice1048

open Finset

theorem character_card {q : ℕ} [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem character_average_bound {q : ℕ} [NeZero q] (a : ZMod q)
    (T : DirichletCharacter ℂ q → ℂ) (B : ℝ)
    (hT : ∀ χ, ‖T χ‖ ≤ B) :
    ‖(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a) * T χ‖ ≤ B := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hsum : ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * T χ‖ ≤
      (q.totient : ℝ) * B := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖star (χ a) * T χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul, norm_star]
        calc
          _ ≤ 1 * B := mul_le_mul (χ.norm_le_one a) (hT χ) (norm_nonneg _) zero_le_one
          _ = B := one_mul _
      _ = _ := by simp [character_card]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hφ.ne', one_mul]

theorem sqrt_le_cube {q : ℕ} (hq : 1 ≤ q) : Real.sqrt q ≤ (q : ℝ) ^ 3 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ (q : ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
    _ ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg ((q : ℝ) - 1)]

end MuPrice1048
