import TwoPins

/-!
Proof of the frozen pin `TwoPins.LamUnit` (node n43 of Two).
Mathlib: `liouville n = (-1) ^ Ω n` for `n ≠ 0` (`ArithmeticFunction.liouville_apply`), and `(-1) ^ k = 1 ∨ (-1) ^ k = -1`
(`neg_one_pow_eq_or`). `Two.lam n` is by definition the cast `((liouville n : ℤ) : ℂ)` (frozen `TwoDefs`).
-/

namespace TwoPinsPfLamUnit

theorem liouville_unit (n : ℕ) (hn : 1 ≤ n) :
    ArithmeticFunction.liouville n = 1 ∨ ArithmeticFunction.liouville n = -1 := by
  rw [ArithmeticFunction.liouville_apply (Nat.one_le_iff_ne_zero.mp hn)]
  exact neg_one_pow_eq_or ℤ _

theorem lam_unit (n : ℕ) (hn : 1 ≤ n) : Two.lam n = 1 ∨ Two.lam n = -1 := by
  show ((ArithmeticFunction.liouville n : ℤ) : ℂ) = 1 ∨ ((ArithmeticFunction.liouville n : ℤ) : ℂ) = -1
  rcases liouville_unit n hn with h | h
  · left
    rw [h, Int.cast_one]
  · right
    rw [h, Int.cast_neg, Int.cast_one]

theorem liouville_zero : ArithmeticFunction.liouville 0 = 0 :=
  ArithmeticFunction.map_zero

theorem lamUnit : TwoPins.LamUnit :=
  ⟨liouville_unit, lam_unit, liouville_zero⟩

end TwoPinsPfLamUnit
