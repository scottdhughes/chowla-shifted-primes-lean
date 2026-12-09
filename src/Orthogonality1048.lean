import Mathlib

namespace MuPrice1048

open Finset

theorem inverse_value_eq_conj {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) : χ a⁻¹ = star (χ a) := by
  have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
  have hm : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit a ha, map_one]
  exact (eq_inv_of_mul_eq_one_left hm).trans (Complex.inv_eq_conj hn)

theorem reduced_orthogonality {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (n : ZMod q) :
    (if n = a then (1 : ℂ) else 0) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a) * χ n := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp_rw [← inverse_value_eq_conj _ ha]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha n]
  by_cases h : n = a
  · simp [h, hφ]
  · simp [h, Ne.symm h]

theorem reduced_orthogonality_nat {q : ℕ} [NeZero q] {a : ℕ}
    (ha : a.Coprime q) (n : ℕ) :
    (if (n : ZMod q) = a then (1 : ℂ) else 0) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, star (χ a) * χ n :=
  reduced_orthogonality ((ZMod.isUnit_iff_coprime a q).mpr ha) n

theorem class_sum_eq_character_average {q : ℕ} [NeZero q] {a : ℕ}
    (ha : a.Coprime q) (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ s, if (n : ZMod q) = a then f n else 0) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        star (χ a) * ∑ n ∈ s, χ n * f n := by
  classical
  calc
    _ = ∑ n ∈ s, ((if (n : ZMod q) = a then (1 : ℂ) else 0) * f n) := by
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ = ∑ n ∈ s, ((q.totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ n)) * f n := by
      simp_rw [reduced_orthogonality_nat ha]
    _ = _ := by
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]

end MuPrice1048
