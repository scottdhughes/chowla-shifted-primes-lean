import SqUnmarkedArith1434

namespace SqUnmarked1434
open Finset Classical

lemma prime_upper (ν : ℤ) (w : ℝ) (p : ℕ) (hp : p.Prime) :
    F ν w p / (p : ℝ) ≤ Sq.b p / (p : ℝ) + 3 * (p : ℝ) ^ (-2 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [F_prime ν w p hp]
  by_cases he : (p : ℝ) ≤ w ∧ ¬ p ∣ 2 * ν.natAbs
  · have hp3 := eligible ν w p hp he
    have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := mul_pos hp0 (by linarith)
    have hid : Sq.b p * a ν w p / (p : ℝ) =
        Sq.b p / (p : ℝ) + Sq.b p / ((p : ℝ) * ((p : ℝ) - 2)) := by
      simp only [a, if_pos he]
      field_simp [hp0.ne', show (p : ℝ) - 2 ≠ 0 by linarith]
      <;> ring
    rw [hid, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_two]
    have h1 : Sq.b p / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) :=
      div_le_div_of_nonneg_right (OwnerSqPins.lePin p) hden.le
    have h2 : 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 / (p : ℝ)^2 := by
      rw [div_le_div_iff₀ hden (sq_pos_of_pos hp0)]
      nlinarith
    have h3 : 3 / (p : ℝ)^2 = 3 * ((p : ℝ)^2)⁻¹ := div_eq_mul_inv _ _
    linarith
  · simp only [a, if_neg he, mul_one]
    have : 0 ≤ 3 * (p : ℝ)^(-2 : ℝ) := by positivity
    linarith

lemma prime_sum_upper (hBS : Sq.BSumBody) :
    ∃ Cs : ℝ, ∀ (ν : ℤ) (w x : ℝ), 3 ≤ x →
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, F ν w p / (p : ℝ) ≤
        1 / 2 * Real.log (Real.log x) + Cs := by
  obtain ⟨C, hC⟩ := hBS
  refine ⟨C + 3 * ∑' n : ℕ, (n : ℝ)^(-2 : ℝ), ?_⟩
  intro ν w x hx
  have hsum := sum_le_sum (s := (Icc 1 ⌊x⌋₊).filter Nat.Prime)
    (fun p hp => prime_upper ν w p (mem_filter.mp hp).2)
  rw [sum_add_distrib, ← mul_sum] at hsum
  have ht : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)^(-2 : ℝ) ≤
      ∑' n : ℕ, (n : ℝ)^(-2 : ℝ) :=
    Summable.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.summable_nat_rpow.mpr (by norm_num))
  linarith [hC x hx]

lemma model_domination (hVF : SqModel.VwFactor) (ν : ℤ) (hν : ν ≠ 0) (w : ℝ) (z : ℤ) :
    ‖Mob.atInt (SqModel.bv ν w) z‖ ≤ B ν * Trunc.atR (F ν w) z := by
  by_cases hz : 0 < z
  · have hn : 1 ≤ z.toNat := by omega
    have heq : Sq.b z.toNat * SqModel.vw ν w z.toNat = SqModel.vw ν w 1 * F ν w z.toNat := by
      rw [hVF ν w z.toNat hn, F, H_eq]
      ring
    simp only [Mob.atInt, Trunc.atR, if_pos hz, SqModel.bv, Complex.norm_real,
      Real.norm_eq_abs, heq]
    rw [abs_of_nonneg (mul_nonneg (vw_one_nonneg ν w) ((F_mult ν w).2.2 z.toNat))]
    exact mul_le_mul_of_nonneg_right (vw_one_le ν hν w) ((F_mult ν w).2.2 _)
  · simp [Mob.atInt, Trunc.atR, hz]

end SqUnmarked1434
