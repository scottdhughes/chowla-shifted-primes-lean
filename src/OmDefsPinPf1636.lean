import OmFinalPlan

/-!
# Proof of `OmFinalPlan.DefsPin`

`theorem defsPin : OmFinalPlan.DefsPin`; no `--uses`. Fresh namespace `OmDefsPinPf1636`; imports the frozen plan
file only. The prime factorisations of the literals are computed by Mathlib's `Nat.primeFactorsList` simproc;
`Nat.primeFactors = primeFactorsList.toFinset` (`Nat.toFinset_factors`) and
`Nat.factorization n p = count p (primeFactorsList n)` (`Nat.primeFactorsList_count_eq`) turn `sqf` and
`IsSqfull` into finite list computations; `Split` uses `Nat.Prime.squarefree` and `Nat.Coprime` by `norm_num`.
-/

namespace OmDefsPinPf1636

open OmFinalPlan

/-- `sqf` through the list of prime factors. -/
theorem sqfEval (N : ℕ) : sqf N =
    ∏ p ∈ (N.primeFactorsList.toFinset).filter (fun p : ℕ => 2 ≤ N.primeFactorsList.count p),
      p ^ N.primeFactorsList.count p := by
  unfold sqf
  simp only [Nat.toFinset_factors, Nat.primeFactorsList_count_eq]

theorem sqf72 : sqf 72 = 72 := by rw [sqfEval]; simp; decide
theorem sqf12 : sqf 12 = 4 := by rw [sqfEval]; simp; decide
theorem sqf45 : sqf 45 = 9 := by rw [sqfEval]; simp; decide
theorem sqf30 : sqf 30 = 1 := by rw [sqfEval]; simp
theorem sqf1 : sqf 1 = 1 := by rw [sqfEval]; simp
theorem sqf0 : sqf 0 = 1 := by rw [sqfEval]; simp

theorem full72 : IsSqfull 72 := by
  unfold IsSqfull; rw [← Nat.toFinset_factors]; simp

theorem notFull12 : ¬ IsSqfull 12 := by
  unfold IsSqfull; rw [← Nat.toFinset_factors]; simp

theorem split4_12 : Split 4 12 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  show Squarefree (12 / 4)
  norm_num
  exact Nat.prime_three.squarefree

theorem notSplit2_12 : ¬ Split 2 12 := by
  rintro ⟨-, -, h⟩
  norm_num at h

theorem split9_45 : Split 9 45 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  show Squarefree (45 / 9)
  norm_num
  exact Nat.prime_five.squarefree

theorem notSplit3_45 : ¬ Split 3 45 := by
  rintro ⟨-, -, h⟩
  norm_num at h

theorem w12 : W 12 = 27 / 2 := by
  unfold W
  rw [ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardDistinctFactors_apply]
  simp
  norm_num

theorem w1 : W 1 = 1 := by unfold W; simp

theorem q1 : Qf 1 = 0 := by unfold Qf; simp

theorem rHalf : rf (1 / 2) = 1 := by unfold rf; norm_num

theorem r1 : rf 1 = 3 / 2 := by unfold rf; norm_num

theorem defsPin : OmFinalPlan.DefsPin :=
  ⟨sqf72, sqf12, sqf45, sqf30, sqf1, sqf0, full72, notFull12, split4_12, notSplit2_12, split9_45,
    notSplit3_45, w12, w1, q1, rHalf, r1⟩

end OmDefsPinPf1636
