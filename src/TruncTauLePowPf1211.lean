import T3Moments1099
import TruncPlan

/-! Draft proof of `TruncPlan.TauLePow`. Fresh namespace. -/

namespace TruncTauLePowPf1211

theorem choose_le_succ_pow (v k : ℕ) : (v + k).choose k ≤ (v + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.add_one_mul_choose_eq (v + k) k
    have key : (v + (k + 1)).choose (k + 1) * (k + 1) ≤ (v + 1) ^ (k + 1) * (k + 1) := by
      rw [show v + (k + 1) = v + k + 1 by omega, ← h]
      calc (v + k + 1) * (v + k).choose k ≤ (v + k + 1) * (v + 1) ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ ((v + 1) * (k + 1)) * (v + 1) ^ k := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (v + 1) ^ (k + 1) * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos k)

theorem tauLePow : TruncPlan.TauLePow := by
  intro C n hC
  by_cases hn : n = 0
  · subst hn; simp [TypeI.tau]
  obtain ⟨k, rfl⟩ : ∃ k, C = k + 1 := ⟨C - 1, by omega⟩
  rw [CofT3Moments1099.tau_factorization (k + 1) n hn, Nat.card_divisors hn, Nat.add_sub_cancel,
    ← Finset.prod_pow]
  apply Finset.prod_le_prod' 
  intro p hp
  rw [CofT3Moments1099.tau_prime_choose k _ p (Nat.prime_of_mem_primeFactors hp)]
  exact choose_le_succ_pow _ k

end TruncTauLePowPf1211
