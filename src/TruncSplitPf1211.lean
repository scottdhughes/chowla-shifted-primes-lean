import TruncPlan

/-! Draft proof of `TruncPlan.Split` from `TruncPlan.FbSplit` and `TruncPlan.SigScale`. -/

namespace TruncSplitPf1211

open TruncPlan Finset

theorem split (hF : TruncPlan.FbSplit) (hS : TruncPlan.SigScale) : TruncPlan.Split := by
  intro X ω ξ γ fa ν x C V hdis hC hV hN
  have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  have hV0 : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have key : ∀ N, TypeI.Fb X (EngineEnd.sig ξ) (gLow V γ) N = (C : ℂ) ^ X.K * (V : ℂ) *
      TypeI.Fb X (EngineEnd.sig (fun p => ξ p / (C : ℂ))) (fun h => gLow V γ h / (V : ℂ)) N := by
    intro N
    unfold TypeI.Fb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hS X ξ (C : ℂ) hdis a]
    split_ifs
    · field_simp
    · simp
  unfold WS
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hN1 : 1 ≤ ((fa : ℤ) * (n : ℤ) + ν).toNat := by
    have := hN n hn; omega
  rw [hF X (EngineEnd.sig ξ) γ V _ hN1, key]
  ring

end TruncSplitPf1211
