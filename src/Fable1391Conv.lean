import SqTwistPlan

/-!
# `SqTwistPlan.PsiConv` (n22): `χ Λ = (χ μ) ⋆ (χ log)`

From Mathlib's `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt` (`(μ : ArithmeticFunction ℝ) * log = Λ`)
and the complete multiplicativity `χ (d m) = χ d χ m` on each divisor pair `d m = n`. At `n = 0` the
antidiagonal is empty and `Λ 0 = 0`.
-/

namespace Fable1391Conv

open Finset

theorem psiConv : SqTwistPlan.PsiConv := by
  intro q χ n
  have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) =
      ∑ z ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius z.1 : ℤ) : ℝ) * Real.log z.2 := by
    rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
  rw [hΛ, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' : z.1 * z.2 = n := (Nat.mem_divisorsAntidiagonal.mp hz).1
  have hχ : χ (n : ZMod q) = χ (z.1 : ZMod q) * χ (z.2 : ZMod q) := by
    rw [← hz', Nat.cast_mul, map_mul]
  rw [hχ, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

end Fable1391Conv
