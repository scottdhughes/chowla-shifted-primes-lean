import CofPins

namespace CofMobMu954
open Finset

theorem mobMu (hPart : CofPins.SRPart) : CofPins.MobMu := by
  intro x κ
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · simpa using (show |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  · simpa using (show |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  · intro n _ _
    set Z := Real.exp (Real.log x ^ (1 - κ))
    obtain ⟨h1, h2⟩ := hPart Z n
    have h3 : ArithmeticFunction.moebius n =
        ArithmeticFunction.moebius (ArcsAL.sPart Z n) * ArithmeticFunction.moebius (ArcsAL.rPart Z n) := by
      conv_lhs => rw [← h1]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h2
    beta_reduce
    rw [h3]
    push_cast
    ring


end CofMobMu954
