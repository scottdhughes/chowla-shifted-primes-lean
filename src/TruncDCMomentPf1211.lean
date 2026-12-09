import T3Moments1099
import TruncPlan

/-! Draft proof of `Trunc.DCMoment` from `TruncPlan.SqLe` and `CofT3Moments1099.tau_summatory`. Fresh namespace. -/

namespace TruncDCMomentPf1211

open Finset

theorem dcMoment (hSq : TruncPlan.SqLe) : Trunc.DCMoment := by
  intro C M hC
  have hk : C ^ 2 - 1 + 1 = C ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hC)
  have hset : Icc 1 M = Ioc 0 M := by ext n; simp; omega
  calc ∑ h ∈ Icc 1 M, (TypeI.tau C h : ℝ) ^ 2
      ≤ ∑ h ∈ Ioc 0 M, (TypeI.tau (C ^ 2 - 1 + 1) h : ℝ) := by
        rw [hset, hk]
        exact sum_le_sum fun h _ => by exact_mod_cast hSq C h
    _ ≤ _ := CofT3Moments1099.tau_summatory (C ^ 2 - 1) M

end TruncDCMomentPf1211
