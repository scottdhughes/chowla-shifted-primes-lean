import T3Moments1099
import TruncPlan

/-! Draft proof of `TruncPlan.PrimePow`. Fresh namespace. -/

namespace TruncArithPf1211

theorem choose_le_pow (k j : ℕ) : (j + k).choose k ≤ (k + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.choose_mul_succ_eq (j + k) k
    have hs : j + k + 1 - k = j + 1 := by omega
    rw [hs, show j + k + 1 = j + 1 + k by omega] at h
    have key : (j + 1 + k).choose k * (j + 1) ≤ (k + 1) ^ (j + 1) * (j + 1) := by
      rw [← h]
      calc (j + k).choose k * (j + 1 + k) ≤ (k + 1) ^ j * (j + 1 + k) := Nat.mul_le_mul_right _ ih
        _ ≤ (k + 1) ^ j * ((k + 1) * (j + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (k + 1) ^ (j + 1) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos j)

theorem primePow : TruncPlan.PrimePow := by
  intro C p j hC hp
  obtain ⟨k, rfl⟩ : ∃ k, C = k + 1 := ⟨C - 1, by omega⟩
  rw [CofT3Moments1099.tau_prime_choose k j p hp]
  exact choose_le_pow k j

end TruncArithPf1211
