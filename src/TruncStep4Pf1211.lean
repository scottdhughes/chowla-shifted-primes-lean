import TruncPlan

/-! Draft proofs of `TruncPlan.FbSplit` and `TruncPlan.SigScale`. Fresh namespace. -/

namespace TruncStep4Pf1211

open TruncPlan Finset

theorem fbSplit : TruncPlan.FbSplit := by
  intro X ξ γ V N hN
  unfold TypeI.Fb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hd : TypeI.av a ∣ N
  · have hav : 0 < TypeI.av a := Nat.pos_of_dvd_of_pos hd hN
    have hpos : 0 < N / TypeI.av a := Nat.div_pos (Nat.le_of_dvd hN hd) hav
    simp only [hd, ite_true]
    rw [← mul_add]
    congr 1
    by_cases hc : ‖γ (N / TypeI.av a)‖ ≤ V
    · simp [gLow, gHigh, hpos, hc, not_lt.mpr hc]
    · simp [gLow, gHigh, hpos, hc, lt_of_not_ge hc]
  · simp [hd]

theorem sigScale : TruncPlan.SigScale := by
  intro X σ C hdis a
  have hprime : ∀ i, (a i).1.Prime := fun i => (Finset.mem_filter.mp (a i).2).2
  have hinj : Function.Injective (fun i => (a i).1) := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdis i j hne) (a i).2 (by simp [hij])
  have hav : TypeI.av a = ∏ p ∈ univ.image (fun i => (a i).1), p := by
    unfold TypeI.av
    rw [Finset.prod_image (fun i _ j _ h => hinj h)]
  have hpf : (TypeI.av a).primeFactors = univ.image (fun i => (a i).1) := by
    rw [hav]
    exact Nat.primeFactors_prod (fun p hp => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hprime i)
  unfold EngineEnd.sig
  rw [hpf, Finset.prod_image (fun i _ j _ h => hinj h), Finset.prod_image (fun i _ j _ h => hinj h),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end TruncStep4Pf1211
