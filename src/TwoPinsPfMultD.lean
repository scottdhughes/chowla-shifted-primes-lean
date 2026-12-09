import TwoPins

/-!
Proof of the frozen pin `TwoPins.MultDLamMu` (node n39 of Two).
`Two.lam n = ((liouville n : ℤ) : ℂ)` and `Two.mu n = ((moebius n : ℤ) : ℂ)` by definition (frozen `TwoDefs`);
`Mob.MultD f` is `f 1 = 1 ∧ (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) ∧ ∀ n, ‖f n‖ ≤ 1` (frozen `MobDefs`).
Mathlib: `liouville_apply_one`, `liouville_apply_mul` (all `m, n`), `liouville_apply`, `cardFactors_apply_prime`,
`cardFactors_apply_prime_pow`, `isMultiplicative_moebius`, `moebius_eq_or`, `moebius_apply_prime`,
`moebius_apply_prime_pow`.
-/

namespace TwoPinsPfMultD

theorem lam_one : Two.lam 1 = 1 := by
  show ((ArithmeticFunction.liouville 1 : ℤ) : ℂ) = 1
  rw [ArithmeticFunction.liouville_apply_one, Int.cast_one]

theorem lam_mul (m n : ℕ) (_hmn : Nat.Coprime m n) : Two.lam (m * n) = Two.lam m * Two.lam n := by
  show ((ArithmeticFunction.liouville (m * n) : ℤ) : ℂ) =
    ((ArithmeticFunction.liouville m : ℤ) : ℂ) * ((ArithmeticFunction.liouville n : ℤ) : ℂ)
  rw [ArithmeticFunction.liouville_apply_mul, Int.cast_mul]

theorem lam_norm_le (n : ℕ) : ‖Two.lam n‖ ≤ 1 := by
  show ‖((ArithmeticFunction.liouville n : ℤ) : ℂ)‖ ≤ 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ArithmeticFunction.map_zero, Int.cast_zero, norm_zero]
    exact zero_le_one
  · rw [ArithmeticFunction.liouville_apply hn.ne']
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h
    · rw [h, Int.cast_one, norm_one]
    · rw [h, Int.cast_neg, Int.cast_one, norm_neg, norm_one]

theorem mu_one : Two.mu 1 = 1 := by
  show ((ArithmeticFunction.moebius 1 : ℤ) : ℂ) = 1
  rw [ArithmeticFunction.isMultiplicative_moebius.map_one, Int.cast_one]

theorem mu_mul (m n : ℕ) (hmn : Nat.Coprime m n) : Two.mu (m * n) = Two.mu m * Two.mu n := by
  show ((ArithmeticFunction.moebius (m * n) : ℤ) : ℂ) =
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul]

theorem mu_norm_le (n : ℕ) : ‖Two.mu n‖ ≤ 1 := by
  show ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h
  · rw [h, Int.cast_zero, norm_zero]
    exact zero_le_one
  · rw [h, Int.cast_one, norm_one]
  · rw [h, Int.cast_neg, Int.cast_one, norm_neg, norm_one]

theorem lam_prime (p : ℕ) (hp : p.Prime) : Two.lam p = -1 := by
  show ((ArithmeticFunction.liouville p : ℤ) : ℂ) = -1
  rw [ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp, pow_one,
    Int.cast_neg, Int.cast_one]

theorem mu_prime (p : ℕ) (hp : p.Prime) : Two.mu p = -1 := by
  show ((ArithmeticFunction.moebius p : ℤ) : ℂ) = -1
  rw [ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one]

theorem lam_four : Two.lam 4 = 1 := by
  show ((ArithmeticFunction.liouville 4 : ℤ) : ℂ) = 1
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ArithmeticFunction.liouville_apply (by norm_num),
    ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
  norm_num

theorem mu_four : Two.mu 4 = 0 := by
  show ((ArithmeticFunction.moebius 4 : ℤ) : ℂ) = 0
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
  norm_num

theorem lam_zero : Two.lam 0 = 0 := by
  show ((ArithmeticFunction.liouville 0 : ℤ) : ℂ) = 0
  rw [ArithmeticFunction.map_zero, Int.cast_zero]

theorem mu_zero : Two.mu 0 = 0 := by
  show ((ArithmeticFunction.moebius 0 : ℤ) : ℂ) = 0
  rw [ArithmeticFunction.map_zero, Int.cast_zero]

theorem multDLamMu : TwoPins.MultDLamMu :=
  ⟨⟨lam_one, lam_mul, lam_norm_le⟩, ⟨mu_one, mu_mul, mu_norm_le⟩,
    fun p hp => ⟨lam_prime p hp, mu_prime p hp⟩, lam_four, mu_four, lam_zero, mu_zero⟩

end TwoPinsPfMultD
