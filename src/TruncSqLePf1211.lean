import T3Moments1099
import TruncPlan

/-! Draft proof of `TruncPlan.SqLe`. Fresh namespace. -/

namespace TruncSqLePf1211

theorem sq_ratio (C e : ℕ) : (e + C) ^ 2 ≤ (e + C ^ 2) * (e + 1) := by
  zify
  nlinarith [mul_nonneg (Int.natCast_nonneg e) (sq_nonneg ((C : ℤ) - 1))]

theorem prime_pow_sq (k p : ℕ) (hp : p.Prime) (e : ℕ) :
    TypeI.tau (k + 1) (p ^ e) ^ 2 ≤ TypeI.tau ((k + 1) ^ 2) (p ^ e) := by
  obtain ⟨K, hK⟩ : ∃ K, (k + 1) ^ 2 = K + 1 := ⟨(k + 1) ^ 2 - 1, by
    have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k); omega⟩
  rw [hK]
  induction e with
  | zero =>
    rw [CofT3Moments1099.tau_prime_choose k 0 p hp, CofT3Moments1099.tau_prime_choose K 0 p hp]
    simp
  | succ e ih =>
    have hs := CofT3Moments1099.tau_prime_ratio k e p hp
    have hL := CofT3Moments1099.tau_prime_ratio K e p hp
    have hr : (e + k + 1) ^ 2 ≤ (e + K + 1) * (e + 1) := by
      have := sq_ratio (k + 1) e
      rw [hK] at this
      simpa [Nat.add_assoc] using this
    have hmul : (e + 1) ^ 2 * TypeI.tau (k + 1) (p ^ (e + 1)) ^ 2 ≤
        (e + 1) ^ 2 * TypeI.tau (K + 1) (p ^ (e + 1)) := by
      calc (e + 1) ^ 2 * TypeI.tau (k + 1) (p ^ (e + 1)) ^ 2
          = ((e + 1) * TypeI.tau (k + 1) (p ^ (e + 1))) ^ 2 := (mul_pow _ _ _).symm
        _ = ((e + k + 1) * TypeI.tau (k + 1) (p ^ e)) ^ 2 := by rw [hs]
        _ = (e + k + 1) ^ 2 * TypeI.tau (k + 1) (p ^ e) ^ 2 := mul_pow _ _ _
        _ ≤ ((e + K + 1) * (e + 1)) * TypeI.tau (K + 1) (p ^ e) := Nat.mul_le_mul hr ih
        _ = (e + 1) * ((e + K + 1) * TypeI.tau (K + 1) (p ^ e)) := by ring
        _ = (e + 1) * ((e + 1) * TypeI.tau (K + 1) (p ^ (e + 1))) := by rw [hL]
        _ = (e + 1) ^ 2 * TypeI.tau (K + 1) (p ^ (e + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

theorem sqLe : TruncPlan.SqLe := by
  intro C n
  by_cases hn : n = 0
  · subst hn; simp [TypeI.tau]
  rcases Nat.eq_zero_or_pos C with hC | hC
  · subst hC
    by_cases h1 : n = 1
    · subst h1; simp [TypeI.tau]
    · simp [TypeI.tau, ArithmeticFunction.one_apply_ne h1]
  obtain ⟨k, rfl⟩ : ∃ k, C = k + 1 := ⟨C - 1, by omega⟩
  rw [CofT3Moments1099.tau_factorization (k + 1) n hn,
    CofT3Moments1099.tau_factorization ((k + 1) ^ 2) n hn, ← Finset.prod_pow]
  exact Finset.prod_le_prod' fun p hp => prime_pow_sq k p (Nat.prime_of_mem_primeFactors hp) _

end TruncSqLePf1211
