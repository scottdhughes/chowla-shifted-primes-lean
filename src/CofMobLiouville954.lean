import CofPins

namespace CofMobLiouville954
open Finset

theorem mobLiouville (hPart : CofPins.SRPart) : CofPins.MobLiouville := by
  intro x κ
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · by_cases hn : n = 0
    · simp [hn]
    · simp [ArithmeticFunction.liouville_apply hn]
  · by_cases hn : n = 0
    · simp [hn]
    · simp [ArithmeticFunction.liouville_apply hn]
  · intro n hn hsq
    set Z := Real.exp (Real.log x ^ (1 - κ))
    obtain ⟨h1, -⟩ := hPart Z n
    have hr0 : ArcsAL.rPart Z n ≠ 0 := hsq.ne_zero
    have h3 : ArithmeticFunction.liouville n =
        ArithmeticFunction.liouville (ArcsAL.sPart Z n) * ArithmeticFunction.liouville (ArcsAL.rPart Z n) := by
      conv_lhs => rw [← h1]
      exact ArithmeticFunction.liouville_apply_mul _ _
    have h4 : ArithmeticFunction.liouville (ArcsAL.rPart Z n) =
        ArithmeticFunction.moebius (ArcsAL.rPart Z n) := by
      rw [ArithmeticFunction.liouville_apply hr0, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    beta_reduce
    rw [h3, h4]
    push_cast
    ring


end CofMobLiouville954
