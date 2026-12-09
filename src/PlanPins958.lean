import CofPlan

namespace PlanPins958
open CofPlan Finset

theorem planPins : CofPlan.PlanPins := by
  have hd : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  have hm1 : mu 1 = 1 := by norm_num [mu]
  have hm2 : mu 2 = -1 := by norm_num [mu, ArithmeticFunction.moebius_apply_prime]
  have hm3 : mu 3 = -1 := by norm_num [mu, ArithmeticFunction.moebius_apply_prime]
  have hm6 : mu 6 = 1 := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (show Nat.Coprime 2 3 by decide)
    norm_num [ArithmeticFunction.moebius_apply_prime] at h
    simpa only [mu, h, Int.cast_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [conv, hd]
  · norm_num [eU, hd, muLe, hm1, hm2, hm3, hm6]
  · norm_num [eU, hd, muLe, hm1, hm2, hm3, hm6]
  · norm_num [eU, hd, muLe, hm1, hm2, hm3, hm6]
  · norm_num [eU, hd, muLe, hm1, hm2, hm3, hm6]
  · norm_num [eU, muLe, hm1]
  · norm_num [eU, muLe]
  · intro U n
    by_cases hn : (n : ℝ) ≤ U
    · simp [muLe, muGt, hn, not_lt.mpr hn]
    · simp [muLe, muGt, hn, lt_of_not_ge hn]
  · intros
    rfl

end PlanPins958
