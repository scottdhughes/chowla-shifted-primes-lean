import TwoPlan

namespace SignExpand1061
open Finset
local notation "λ₁" => ArithmeticFunction.liouville

lemma lam_values {n : ℕ} (hn : 1 ≤ n) : λ₁ n = 1 ∨ λ₁ n = -1 := by
  rw [ArithmeticFunction.liouville_apply (by omega : n ≠ 0)]
  exact neg_one_pow_eq_or ℤ _

theorem main : TwoPlan.SignLamExpand := by
  classical
  intro ν e1 e2 N he1 he2
  let s := (Icc 1 N).filter (fun n : ℕ => 0 < (n : ℤ) + ν)
  have hfilter : (Icc 1 N).filter (fun n : ℕ => λ₁ n = e1 ∧ 0 < (n : ℤ) + ν ∧
      λ₁ ((n : ℤ) + ν).toNat = e2) =
      s.filter (fun n => λ₁ n = e1 ∧ λ₁ ((n : ℤ) + ν).toNat = e2) := by
    ext n
    simp only [mem_filter, s]
    tauto
  have hp (n : ℕ) (hn : n ∈ s) :
      4*(if λ₁ n = e1 ∧ λ₁ ((n : ℤ) + ν).toNat = e2 then (1 : ℤ) else 0) =
        1 + e1*λ₁ n + e2*λ₁ ((n : ℤ)+ν).toNat + e1*e2*(λ₁ n*λ₁ ((n : ℤ)+ν).toNat) := by
    have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hm1 : 1 ≤ ((n : ℤ)+ν).toNat := by
      have := (mem_filter.mp hn).2
      omega
    rcases lam_values hn1 with ha | ha <;>
      rcases lam_values hm1 with hb | hb <;>
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> simp [ha, hb]
  have hs := sum_congr rfl hp
  rw [hfilter]
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
    using hs

end SignExpand1061
