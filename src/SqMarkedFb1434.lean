import SqModelPlan
import MobPinsBase1034

namespace SqMarked1434
open Finset Classical
set_option maxHeartbeats 800000

lemma tdata_one (x κ θ c : ℝ) (T : Finset (Fin (MobPlan.Nstar x κ θ c)))
    (X : Dirty.Data) (hT : T.card = 1) (hX : MobPlan.TData x κ θ c T X) : X.K = 1 := by
  obtain ⟨e,he,himage,_⟩ := hX
  have hinj : Set.InjOn e (↑(univ : Finset (Fin X.K))) := fun _ _ _ _ h => he.injective h
  have hc := card_image_of_injOn hinj
  rw [himage,card_univ,Fintype.card_fin] at hc
  omega

lemma fb_one (X : Dirty.Data) (hK : X.K = 1) (j0 : Fin X.K) (ξ γ : ℕ → ℂ) (N : ℕ) :
    TypeI.Fb X ξ γ N = ∑ p ∈ Dirty.P X j0, if p ∣ N then ξ p * γ (N/p) else 0 := by
  have hj : ∀ j : Fin X.K, j = j0 := by intro j; apply Fin.ext; have := j.isLt; have := j0.isLt; omega
  letI : Unique (Fin X.K) := { default := j0, uniq := hj }
  let e := Equiv.piUnique (fun i : Fin X.K => {p : ℕ // p ∈ Dirty.P X i})
  have hav : ∀ t : (i : Fin X.K) → {p : ℕ // p ∈ Dirty.P X i}, TypeI.av t = (t j0).val := by
    intro t
    unfold TypeI.av
    rw [prod_eq_single j0]
    · intro b _ hb; exact (hb (hj b)).elim
    · intro h; exact (h (mem_univ _)).elim
  unfold TypeI.Fb
  calc
    _ = (∑ p : {p : ℕ // p ∈ Dirty.P X j0}, if p.val ∣ N then ξ p.val * γ (N/p.val) else 0) := by
      apply Fintype.sum_equiv e
      intro t
      change (if TypeI.av t ∣ N then ξ (TypeI.av t) * γ (N/TypeI.av t) else 0) = _
      rw [hav t]
      rfl
    _ = _ := Finset.sum_coe_sort (Dirty.P X j0) (fun p : ℕ => if p ∣ N then ξ p * γ (N/p) else 0)

lemma sig_prime (ξ : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : EngineEnd.sig ξ p = ξ p := by
  simp [EngineEnd.sig,hp.primeFactors]

lemma selected_band (x κ θ c : ℝ) (T : Finset (Fin (MobPlan.Nstar x κ θ c)))
    (X : Dirty.Data) (hX : MobPlan.TData x κ θ c T X) (j : Fin X.K) :
    ∃ i : Fin (MobPlan.Nstar x κ θ c), i ∈ T ∧ Dirty.P X j = MobPlan.bands x κ θ c i := by
  obtain ⟨e,he,him,hbands⟩ := hX
  refine ⟨e j, ?_, ?_⟩
  · rw [← him]; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  · ext p
    simp only [Dirty.P, mem_filter]
    rw [(hbands j).1]
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h,(mem_filter.mp h).2.1⟩

end SqMarked1434
