import TwoPins

/-!
Proof of the frozen pin `TwoPins.DefsPins` (Two). Finite computations at `x = 10`: Mathlib's
`liouville` and `moebius` are evaluated through `Nat.primeFactorsList` (simproc `Nat.primeFactorsList_ofNat`),
`Mob.atInt` and `Two.lam` / `Two.mu` are unfolded, and the sums / filters over `Icc 1 10` are expanded.
-/

namespace TwoPinsPfDefs

open Finset

theorem liouville_eval (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.liouville n = (-1) ^ (Nat.primeFactorsList n).length := by
  rw [ArithmeticFunction.liouville_apply hn, ArithmeticFunction.cardFactors_apply]

theorem moebius_eval (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.moebius n =
      if (Nat.primeFactorsList n).Nodup then (-1) ^ (Nat.primeFactorsList n).length else 0 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h, ArithmeticFunction.cardFactors_apply,
      ite_eq_left ((Nat.squarefree_iff_nodup_primeFactorsList hn).mp h)]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h,
      ite_eq_right (fun h' => h ((Nat.squarefree_iff_nodup_primeFactorsList hn).mpr h'))]

theorem floor10 : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num

theorem icc10 : Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide

theorem defsPins : TwoPins.DefsPins := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intros
    subst_vars
    rw [floor10, icc10]
    simp [Mob.atInt, Two.lam, Two.mu, liouville_eval, moebius_eval, Nat.primeFactorsList_ofNat,
      Finset.filter_insert, Finset.filter_singleton]
    all_goals norm_num

end TwoPinsPfDefs
