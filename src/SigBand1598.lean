import OmModelPlan

/-! Local check: the draft statement `OmPlan.SigBand` is provable. Not a gate submission. -/

namespace SigBand1598

open Finset

theorem sig_av (X : Dirty.Data)
    (hdisj : ∀ i j : Fin X.K, i ≠ j → Disjoint (Dirty.P X i) (Dirty.P X j))
    (z : ℂ) (a : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}) :
    EngineEnd.sig (OmModel.zOm z) (TypeI.av a) = z ^ X.K := by
  have hprime : ∀ i, ((a i).1).Prime := fun i => (Finset.mem_filter.mp (a i).2).2
  have hinj : Function.Injective (fun i => (a i).1) := by
    intro i j hij
    by_contra hne
    have hd := hdisj i j hne
    have hi : (a i).1 ∈ Dirty.P X i := (a i).2
    have hj : (a i).1 ∈ Dirty.P X j := by
      have : (a i).1 = (a j).1 := hij
      rw [this]; exact (a j).2
    exact Finset.disjoint_left.mp hd hi hj
  have hav : TypeI.av a = ∏ p ∈ (univ : Finset (Fin X.K)).image (fun i => (a i).1), p := by
    unfold TypeI.av
    rw [Finset.prod_image (fun i _ j _ h => hinj h)]
  have hpf : (TypeI.av a).primeFactors = (univ : Finset (Fin X.K)).image (fun i => (a i).1) := by
    rw [hav]
    apply Nat.primeFactors_prod
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprime i
  unfold EngineEnd.sig
  rw [hpf, Finset.prod_image (fun i _ j _ h => hinj h)]
  have hz : ∀ i : Fin X.K, OmModel.zOm z (a i).1 = z := by
    intro i
    unfold OmModel.zOm
    rw [ArithmeticFunction.cardFactors_apply_prime (hprime i), pow_one]
  simp only [hz, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sigBand : OmPlan.SigBand := by
  intro X hdisj z γ N
  unfold TypeI.Fb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sig_av X hdisj z a]
  split_ifs <;> simp

end SigBand1598
