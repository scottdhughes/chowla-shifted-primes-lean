import CofPins

namespace CofTauPow954
open Finset

lemma pow3_le (l : ℕ) : (l + 1) ^ 3 ≤ 8 ^ l := by
  induction l with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k + 1 + 1) ^ 3 ≤ (2 * (k + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc (k + 1 + 1) ^ 3 ≤ (2 * (k + 1)) ^ 3 := h1
      _ = 8 * (k + 1) ^ 3 := by ring
      _ ≤ 8 * 8 ^ k := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (k + 1) := by ring

theorem tau3Pow : CofPins.Tau3Pow := by
  refine ⟨pow3_le, ?_⟩
  intro p l hp
  have h : (p ^ l).divisors.card = l + 1 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  rw [h]
  exact_mod_cast pow3_le l


end CofTauPow954
